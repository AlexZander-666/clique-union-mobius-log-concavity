import Cluster.BondOrder
import Cluster.HIdentification

/-! Relabelling and connected-component products for the original weighted bond polynomial. -/

noncomputable section
open scoped Classical BigOperators

namespace ClusterGraphAudit.WeightedBond.BondComponents

open SimpleGraph Finset IncidenceAlgebra Polynomial

section OrderIso

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] [LocallyFiniteOrder P] [LocallyFiniteOrder Q]

omit [Fintype P] [Fintype Q] in
private theorem map_Ico (e : P ≃o Q) (a b : P) :
    (Ico a b).map e.toEquiv.toEmbedding = Ico (e a) (e b) := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [mem_map_equiv, mem_Ico, e.le_iff_le, e.lt_iff_lt]
  change (a ≤ e.toEquiv.symm (e.toEquiv x) ∧ e.toEquiv.symm (e.toEquiv x) < b) ↔ _
  rw [e.toEquiv.symm_apply_apply]

omit [Fintype Q] in
/-- The incidence Möbius function commutes with an order isomorphism. -/
theorem mu_orderIso [DecidableEq P] [DecidableEq Q] (e : P ≃o Q) (a b : P) :
    mu ℤ (e a) (e b) = mu ℤ a b := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    by_cases hab : a = b
    · simp [hab]
    · rw [mu_eq_neg_sum_Ico_of_ne (e.injective.ne hab), mu_eq_neg_sum_Ico_of_ne hab,
        ← map_Ico e, sum_map]
      exact congrArg Neg.neg (sum_congr rfl fun x hx ↦ ih x (mem_Ico.mp hx).2)

omit [Fintype P] [Fintype Q] [LocallyFiniteOrder P] [LocallyFiniteOrder Q] in
private theorem isMax_orderIso (e : P ≃o Q) (a : P) : IsMax (e a) ↔ IsMax a := by
  constructor
  · intro h b hab
    exact e.le_iff_le.mp (h (e.monotone hab))
  · intro h b hab
    obtain ⟨c, rfl⟩ := e.surjective b
    exact e.monotone (h (e.le_iff_le.mp hab))

/-- A weight-preserving order isomorphism preserves the original maximal-element sum. -/
theorem maximalPolynomial_orderIso [OrderBot P] [OrderBot Q] [DecidableEq P] [DecidableEq Q]
    (e : P ≃o Q)
    (w : P → ℕ) (v : Q → ℕ) (hw : ∀ a, w a = v (e a)) :
    Mobius.maximalPolynomial P w = Mobius.maximalPolynomial Q v := by
  unfold Mobius.maximalPolynomial
  apply Fintype.sum_equiv e.toEquiv
  intro a
  rw [show e.toEquiv a = e a from rfl, isMax_orderIso, ← map_bot e, mu_orderIso, hw]

end OrderIso

section BlockEmbedding

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H)

private def induceImageIso (S : Finset V) : G.induce (S : Set V) ≃g
    H.induce (e.toEmbedding '' (S : Set V)) where
  toEquiv := Equiv.Set.imageOfInjOn e.toEmbedding _ e.injective.injOn
  map_rel_iff' := e.map_rel_iff

omit [Fintype V] [Fintype W] in
private theorem connected_map_iff (S : Finset V) :
    (H.induce (S.map e.toEmbedding : Set W)).Connected ↔ (G.induce (S : Set V)).Connected := by
  rw [Finset.coe_map]
  exact (induceImageIso e S).connected_iff.symm

private def mapBlock (a : Block G) : Block H := by
  refine ⟨⟨a.vertices.map e.toEmbedding, ⟨a.weight, ?_⟩⟩, ?_, ?_⟩
  · have h : a.weight < (a.vertices.map e.toEmbedding).card := by simpa using a.property.1
    exact (h.trans_le (card_le_univ _)).trans (Nat.lt_succ_self _)
  · simpa using a.property.1
  · exact (connected_map_iff e _).mpr a.property.2

private theorem mapBlock_vertices (a : Block G) :
    (mapBlock e a).vertices = a.vertices.map e.toEmbedding := rfl

private theorem mapBlock_weight (a : Block G) : (mapBlock e a).weight = a.weight := rfl

private theorem block_ext {a b : Block G} (hs : a.vertices = b.vertices)
    (hw : a.weight = b.weight) : a = b := Subtype.ext (Prod.ext hs (Fin.ext hw))

private def blockEmbedding : Block G ↪ Block H where
  toFun := mapBlock e
  inj' _a _b h := block_ext ((Finset.map_injective _) (congrArg Block.vertices h))
    (congrArg (fun c : Block H ↦ c.weight) h)

private theorem mapBlock_subset_iff (a b : Block G) :
    (mapBlock e a).vertices ⊆ (mapBlock e b).vertices ↔ a.vertices ⊆ b.vertices :=
  Finset.map_subset_map

private theorem mem_mapBlock (a : Block G) (x : V) :
    e x ∈ (mapBlock e a).vertices ↔ x ∈ a.vertices := Finset.mem_map' e.toEmbedding

private theorem total_map (P : Finset (Block G)) :
    (∑ a ∈ P.map (blockEmbedding e), a.weight) = ∑ a ∈ P, a.weight := by
  rw [sum_map]
  rfl

private theorem filter_mapBlock (P : Finset (Block G)) (b : Block G) :
    (P.map (blockEmbedding e)).filter (fun a ↦ a.vertices ⊆ (mapBlock e b).vertices) =
      (P.filter (fun a ↦ a.vertices ⊆ b.vertices)).map (blockEmbedding e) := by
  rw [filter_map]
  congr 1
  ext a
  simp only [mem_filter, Function.comp_apply, and_congr_right_iff]
  exact fun _ ↦ mapBlock_subset_iff e _ _

private theorem refines_map_iff (P Q : Finset (Block G)) :
    Refines H (P.map (blockEmbedding e)) (Q.map (blockEmbedding e)) ↔ Refines G P Q := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨b, hb, hab⟩ := h.1 _ (mem_map_of_mem (blockEmbedding e) ha)
      obtain ⟨b', hb', rfl⟩ := (mem_map (f := blockEmbedding e)).mp hb
      exact ⟨b', hb', (mapBlock_subset_iff e _ _).mp hab⟩
    · intro b hb
      have hw := h.2 (mapBlock e b) (mem_map_of_mem (blockEmbedding e) hb)
      simpa only [filter_mapBlock e, total_map e, card_map, mapBlock_weight e] using hw
  · intro h
    refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨a', ha', rfl⟩ := (mem_map (f := blockEmbedding e)).mp ha
      obtain ⟨b, hb, hab⟩ := h.1 _ ha'
      exact ⟨mapBlock e b, mem_map_of_mem (blockEmbedding e) hb,
        (mapBlock_subset_iff e _ _).mpr hab⟩
    · intro b hb
      obtain ⟨b', hb', rfl⟩ := (mem_map (f := blockEmbedding e)).mp hb
      have ht : (P.map (blockEmbedding e)).filter
          (fun a ↦ a.vertices ⊆ ((blockEmbedding e) b').vertices) =
          (P.filter (fun a ↦ a.vertices ⊆ b'.vertices)).map (blockEmbedding e) :=
        filter_mapBlock e P b'
      have hw : ((blockEmbedding e) b').weight = b'.weight := rfl
      dsimp only
      rw [ht, total_map, card_map, hw]
      exact h.2 b' hb'

end BlockEmbedding

section GraphIso

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H)

private def relabel (P : Partition G) : Partition H := by
  refine ⟨P.val.map (blockEmbedding e.toEmbedding), ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨a, ⟨ha, hx⟩, hu⟩ := P.property x
  refine ⟨mapBlock e.toEmbedding a,
    ⟨mem_map_of_mem _ ha, (mem_mapBlock e.toEmbedding a x).mpr hx⟩, ?_⟩
  rintro b ⟨hb, hxb⟩
  obtain ⟨b', hb', rfl⟩ := (mem_map (f := blockEmbedding e.toEmbedding)).mp hb
  exact congrArg (mapBlock e.toEmbedding) (hu b' ⟨hb', (mem_mapBlock e.toEmbedding b' x).mp hxb⟩)

private theorem relabel_inverse (P : Partition G) : relabel e.symm (relabel e P) = P := by
  apply Subtype.ext
  change (P.val.map (blockEmbedding e.toEmbedding)).map (blockEmbedding e.symm.toEmbedding) = P.val
  rw [Finset.map_map]
  have he : (blockEmbedding e.toEmbedding).trans (blockEmbedding e.symm.toEmbedding) =
      Function.Embedding.refl (Block G) := by
    apply Function.Embedding.ext
    intro a
    apply block_ext
    · simp only [Function.Embedding.trans_apply, Function.Embedding.refl_apply]
      change (a.vertices.map e.toEquiv.toEmbedding).map e.toEquiv.symm.toEmbedding = a.vertices
      ext x
      simp only [mem_map_equiv, Equiv.symm_symm, e.toEquiv.symm_apply_apply]
    · rfl
  rw [he, map_refl]

/-- A graph isomorphism transports the blocks and their weights, preserving original refinement. -/
def orderedPartitionIso : OrderedPartition G ≃o OrderedPartition H where
  toFun P := ⟨relabel e P.partition⟩
  invFun P := ⟨relabel e.symm P.partition⟩
  left_inv P := congrArg OrderedPartition.mk (relabel_inverse e P.partition)
  right_inv P := congrArg OrderedPartition.mk (relabel_inverse e.symm P.partition)
  map_rel_iff' := refines_map_iff e.toEmbedding _ _

theorem totalWeight_iso (P : OrderedPartition G) :
    totalWeight (orderedPartitionIso e P) = totalWeight P := total_map e.toEmbedding _

/-- The Möbius polynomial formed from actual maximal weighted partitions is label invariant. -/
theorem mobiusPolynomial_iso (φ : G ≃g H) : mobiusPolynomial G = mobiusPolynomial H :=
  maximalPolynomial_orderIso (orderedPartitionIso φ) totalWeight totalWeight
    (fun P ↦ (totalWeight_iso φ P).symm)

end GraphIso

section Components

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private local instance componentFintype (c : G.ConnectedComponent) : Fintype c :=
  Fintype.ofFinite _

private abbrev componentEmbedding (c : G.ConnectedComponent) : c.toSimpleGraph ↪g G :=
  SimpleGraph.Embedding.induce c.supp

private theorem mapBlock_component (c : G.ConnectedComponent) (a : Block c.toSimpleGraph) :
    (mapBlock (componentEmbedding c) a).component = c := by
  obtain ⟨x, hx⟩ := a.nonempty
  exact ((mapBlock (componentEmbedding c) a).component_eq_of_mem
    ((mem_mapBlock (componentEmbedding c) a x).mpr hx)).trans x.property

private theorem mapBlock_surjective_on_component (c : G.ConnectedComponent) (b : Block G)
    (hc : b.component = c) :
    ∃ a : Block c.toSimpleGraph, mapBlock (componentEmbedding c) a = b := by
  let f := (componentEmbedding c).toEmbedding
  let S := b.vertices.preimage f f.injective.injOn
  have hm : S.map f = b.vertices := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := (mem_map (f := f)).mp hx
      exact mem_preimage.mp hy
    · intro hx
      have hxc : G.connectedComponentMk x = c := (b.component_eq_of_mem hx).symm.trans hc
      let y : c := ⟨x, hxc⟩
      exact (mem_map (f := f)).mpr ⟨y, mem_preimage.mpr hx, rfl⟩
  have hcard : S.card = b.vertices.card := (card_map f).symm.trans (congrArg Finset.card hm)
  have hw : b.weight < S.card := hcard.symm ▸ b.property.1
  have hbound : b.weight < Fintype.card c + 1 :=
    (hw.trans_le (card_le_univ _)).trans (Nat.lt_succ_self _)
  have hconn : (c.toSimpleGraph.induce (S : Set c)).Connected :=
    (connected_map_iff (componentEmbedding c) S).mp (hm.symm ▸ b.property.2)
  let a : Block c.toSimpleGraph := ⟨⟨S, ⟨b.weight, hbound⟩⟩, hw, hconn⟩
  exact ⟨a, block_ext hm rfl⟩

private def liftComponentPartition (c : G.ConnectedComponent)
    (P : OrderedPartition c.toSimpleGraph) : ComponentPartition c := by
  let f := componentEmbedding c
  refine ⟨P.partition.val.map (blockEmbedding f), ?_, ?_⟩
  · intro a ha
    obtain ⟨x, _, rfl⟩ := (mem_map (f := blockEmbedding f)).mp ha
    exact mapBlock_component c x
  · intro x hx
    let y : c := ⟨x, hx⟩
    obtain ⟨a, ⟨ha, hy⟩, hu⟩ := P.partition.property y
    refine ⟨mapBlock f a, ⟨mem_map_of_mem _ ha, (mem_mapBlock f a y).mpr hy⟩, ?_⟩
    rintro b ⟨hb, hxb⟩
    obtain ⟨b', hb', rfl⟩ := (mem_map (f := blockEmbedding f)).mp hb
    exact congrArg (mapBlock f) (hu b' ⟨hb', (mem_mapBlock f b' y).mp hxb⟩)

private theorem liftComponentPartition_bijective (c : G.ConnectedComponent) :
    Function.Bijective (liftComponentPartition c) := by
  let f := componentEmbedding c
  let emb := blockEmbedding f
  constructor
  · intro P Q h
    apply (orderedPartitionEquiv _).injective
    apply Subtype.ext
    apply Finset.map_injective emb
    exact congrArg Subtype.val h
  · intro P
    let S := P.val.preimage emb emb.injective.injOn
    have hcover : IsPartition c.toSimpleGraph S := by
      intro y
      obtain ⟨a, ⟨ha, hy⟩, hu⟩ := P.property.2 y.val y.property
      obtain ⟨b, rfl⟩ := mapBlock_surjective_on_component c a (P.property.1 a ha)
      refine ⟨b, ⟨mem_preimage.mpr ha, (mem_mapBlock f b y).mp hy⟩, ?_⟩
      rintro a ⟨ha, hy⟩
      apply emb.injective
      exact hu (mapBlock f a) ⟨mem_preimage.mp ha, (mem_mapBlock f a y).mpr hy⟩
    refine ⟨⟨⟨S, hcover⟩⟩, Subtype.ext ?_⟩
    change S.map emb = P.val
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, rfl⟩ := (mem_map (f := emb)).mp ha
      exact mem_preimage.mp hb
    · intro ha
      obtain ⟨b, rfl⟩ := mapBlock_surjective_on_component c a (P.property.1 a ha)
      exact mem_map_of_mem emb (mem_preimage.mpr ha)

private def componentPartitionEquiv (c : G.ConnectedComponent) :
    OrderedPartition c.toSimpleGraph ≃ ComponentPartition c :=
  Equiv.ofBijective (liftComponentPartition c) (liftComponentPartition_bijective c)

private theorem component_refines (c : G.ConnectedComponent)
    (P Q : OrderedPartition c.toSimpleGraph) :
    Refines G (componentPartitionEquiv c P).val (componentPartitionEquiv c Q).val ↔ P ≤ Q :=
  refines_map_iff (componentEmbedding c) _ _

private theorem component_total (c : G.ConnectedComponent) (P : OrderedPartition c.toSimpleGraph) :
    (∑ a ∈ (componentPartitionEquiv c P).val, a.weight) = totalWeight P :=
  total_map (componentEmbedding c) _

/-- Original weighted refinement is the product order on the actual induced component graphs. -/
def orderedPartitionComponents : OrderedPartition G ≃o
    (∀ c : G.ConnectedComponent, OrderedPartition c.toSimpleGraph) where
  toEquiv := (orderedPartitionEquiv G).trans (partitionEquivComponents.trans
    (Equiv.piCongrRight fun c ↦ (componentPartitionEquiv c).symm))
  map_rel_iff' := by
    intro P Q
    change (∀ c, (componentPartitionEquiv c).symm (partitionEquivComponents P.partition c) ≤
      (componentPartitionEquiv c).symm (partitionEquivComponents Q.partition c)) ↔
      Refines G P.partition.val Q.partition.val
    rw [partitionEquiv_refines]
    apply forall_congr'
    intro c
    rw [← component_refines, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The weight of a partition adds over the genuine component partitions. -/
theorem totalWeight_components [Fintype G.ConnectedComponent] (P : OrderedPartition G) :
    totalWeight P = ∑ c, totalWeight (orderedPartitionComponents P c) := by
  unfold totalWeight
  rw [total_weight_eq_sum_slices]
  apply sum_congr rfl
  intro c _
  let U := partitionEquivComponents P.partition c
  have hw := component_total c ((componentPartitionEquiv c).symm U)
  rw [Equiv.apply_symm_apply] at hw
  exact hw

end Components

section DependentProduct

variable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, PartialOrder (A i)]
    [∀ i, LocallyFiniteOrder (A i)]

/-- Incidence Möbius values multiply over a finite dependent product of posets. -/
theorem mu_pi (a b : ∀ i, A i) :
    mu ℤ a b = ∏ i, mu ℤ (a i) (b i) := by
  let f : IncidenceAlgebra ℤ (∀ i, A i) := ⟨fun x y ↦ ∏ i, mu ℤ (x i) (y i), by
    intro x y h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (apply_eq_zero_of_not_le hi _)⟩
  have hz : f * zeta ℤ = 1 := by
    ext x y
    rw [mul_apply, one_apply]
    calc
      _ = ∑ u ∈ Icc x y, ∏ i, mu ℤ (x i) (u i) := by
        apply sum_congr rfl
        intro u hu
        rw [zeta_of_le (mem_Icc.mp hu).2, mul_one]
        rfl
      _ = ∏ i, ∑ u ∈ Icc (x i) (y i), mu ℤ (x i) u := by
        rw [Pi.Icc_eq, prod_univ_sum]
      _ = _ := by
        simp_rw [sum_Icc_mu_right]
        by_cases h : x = y
        · subst y
          simp
        · have hne : ¬∀ i, x i = y i := fun hxy ↦ h (funext hxy)
          obtain ⟨i, hi⟩ := not_forall.mp hne
          rw [if_neg h]
          exact prod_eq_zero (mem_univ i) (if_neg hi)
  have hf : f = mu ℤ := by
    calc
      f = f * (zeta ℤ * mu ℤ) := by rw [zeta_mul_mu, mul_one]
      _ = mu ℤ := by rw [← mul_assoc, hz, one_mul]
  rw [← hf]
  rfl

omit [Fintype ι] [∀ i, LocallyFiniteOrder (A i)] in
private theorem isMax_pi (a : ∀ i, A i) : IsMax a ↔ ∀ i, IsMax (a i) := by
  constructor
  · intro h i b hb
    let f := Function.update a i b
    have hm : a ≤ f := by
      intro j
      by_cases he : j = i
      · subst j
        simpa [f] using hb
      · simp [f, Function.update_of_ne he]
    simpa [f] using h hm i
  · intro h b hb i
    exact h i (hb i)

/-- The original maximal-element Möbius sum multiplies on a finite product with additive weight. -/
theorem maximalPolynomial_pi [∀ i, Fintype (A i)] [∀ i, OrderBot (A i)]
    (w : ∀ i, A i → ℕ) :
    Mobius.maximalPolynomial (∀ i, A i) (fun a ↦ ∑ i, w i (a i)) =
      ∏ i, Mobius.maximalPolynomial (A i) (w i) := by
  unfold Mobius.maximalPolynomial
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  by_cases h : ∀ i, IsMax (a i)
  · rw [if_pos ((isMax_pi a).mpr h), mu_pi]
    simp only [h, if_pos, Pi.bot_apply]
    rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum]
  · rw [if_neg (mt (isMax_pi a).mp h)]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

end DependentProduct

section Product

variable {V : Type*} [Fintype V]

attribute [local instance] componentFintype

/-- On any finite graph the original Möbius polynomial factors over its connected components. -/
theorem mobiusPolynomial_components (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    mobiusPolynomial G = ∏ c : G.ConnectedComponent, mobiusPolynomial c.toSimpleGraph := by
  unfold mobiusPolynomial
  refine (maximalPolynomial_orderIso (orderedPartitionComponents (G := G)) totalWeight
    (fun a ↦ ∑ c, totalWeight (a c)) totalWeight_components).trans ?_
  exact maximalPolynomial_pi (A := fun c : G.ConnectedComponent ↦ OrderedPartition c.toSimpleGraph)
    (fun _ P ↦ totalWeight P)

private abbrev completeMobius (m : Size) := mobiusPolynomial (⊤ : SimpleGraph (Fin m.val))

/-- The factors are themselves maximal-element Möbius sums for the actual complete graphs. -/
theorem mobiusPolynomial_unionOfCliques (s : List Size) :
    mobiusPolynomial (unionOfCliques s) = (s.map completeMobius).prod := by
  let : Fintype (unionOfCliques s).ConnectedComponent := Fintype.ofFinite _
  rw [mobiusPolynomial_components, ← List.ofFn_getElem_eq_map s completeMobius, List.prod_ofFn]
  symm
  apply Fintype.prod_equiv (HIdentification.cliqueComponents s)
  intro j
  exact mobiusPolynomial_iso (HIdentification.cliqueComponentIso s j)

theorem mobiusPolynomial_of_iso_union {G : SimpleGraph V} {s : List Size}
    (e : G ≃g unionOfCliques s) :
    mobiusPolynomial G =
      (s.map (fun m ↦ mobiusPolynomial (⊤ : SimpleGraph (Fin m.val)))).prod :=
  (mobiusPolynomial_iso e).trans (mobiusPolynomial_unionOfCliques s)

end Product

#print axioms mu_orderIso
#print axioms maximalPolynomial_orderIso
#print axioms orderedPartitionIso
#print axioms mobiusPolynomial_iso
#print axioms orderedPartitionComponents
#print axioms totalWeight_components
#print axioms mu_pi
#print axioms maximalPolynomial_pi
#print axioms mobiusPolynomial_components
#print axioms mobiusPolynomial_unionOfCliques
#print axioms mobiusPolynomial_of_iso_union

end ClusterGraphAudit.WeightedBond.BondComponents
