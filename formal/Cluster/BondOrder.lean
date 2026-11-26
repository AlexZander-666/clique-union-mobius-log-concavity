import Cluster.WeightedBond
import Cluster.MobiusPolynomial

/-! The original weighted refinement as a finite partial order. -/

noncomputable section
open scoped Classical BigOperators

namespace ClusterGraphAudit.WeightedBond

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem blocks_eq_of_common_vertex (P : Partition G) {a b : Block G} {x : V}
    (ha : a ∈ P.val) (hb : b ∈ P.val) (hxa : x ∈ a.vertices) (hxb : x ∈ b.vertices) :
    a = b :=
  (P.property x).unique ⟨ha, hxa⟩ ⟨hb, hxb⟩

/-- Refinement is transitive. Each intermediate block contributes the sum of the
weights and the number of blocks in its disjoint family of finer blocks. -/
theorem refines_trans (P Q R : Partition G) (hPQ : Refines G P.val Q.val)
    (hQR : Refines G Q.val R.val) : Refines G P.val R.val := by
  constructor
  · intro a ha
    obtain ⟨b, hb, hab⟩ := hPQ.1 a ha
    obtain ⟨c, hc, hbc⟩ := hQR.1 b hb
    exact ⟨c, hc, hab.trans hbc⟩
  · intro c hc
    let middle := Q.val.filter (fun b ↦ b.vertices ⊆ c.vertices)
    let pieces (b : Block G) := P.val.filter (fun a ↦ a.vertices ⊆ b.vertices)
    have hcover : P.val.filter (fun a ↦ a.vertices ⊆ c.vertices) = middle.biUnion pieces := by
      ext a
      simp only [middle, pieces, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨ha, hac⟩
        obtain ⟨b, hb, hab⟩ := hPQ.1 a ha
        obtain ⟨c', hc', hbc'⟩ := hQR.1 b hb
        obtain ⟨x, hx⟩ := a.nonempty
        have hcc' := blocks_eq_of_common_vertex R hc' hc (hbc' (hab hx)) (hac hx)
        exact ⟨b, ⟨hb, hcc' ▸ hbc'⟩, ⟨ha, hab⟩⟩
      · rintro ⟨b, ⟨_, hbc⟩, ⟨ha, hab⟩⟩
        exact ⟨ha, hab.trans hbc⟩
    have hdisjoint : (middle : Set (Block G)).PairwiseDisjoint pieces := by
      intro b hb b' hb' hne
      apply Finset.disjoint_left.mpr
      intro a ha ha'
      obtain ⟨x, hx⟩ := a.nonempty
      have hxab := (Finset.mem_filter.mp ha).2 hx
      have hxab' := (Finset.mem_filter.mp ha').2 hx
      exact hne (blocks_eq_of_common_vertex Q (Finset.mem_filter.mp hb).1
        (Finset.mem_filter.mp hb').1 hxab hxab')
    have hweight :
        (∑ a ∈ P.val.filter (fun a ↦ a.vertices ⊆ c.vertices), a.weight) =
          ∑ b ∈ middle, ∑ a ∈ pieces b, a.weight := by
      rw [hcover, Finset.sum_biUnion hdisjoint]
    have hcard : (P.val.filter (fun a ↦ a.vertices ⊆ c.vertices)).card =
        ∑ b ∈ middle, (pieces b).card := by
      rw [hcover, Finset.card_biUnion hdisjoint]
    have hlow : (∑ b ∈ middle, ∑ a ∈ pieces b, a.weight) ≤ ∑ b ∈ middle, b.weight :=
      Finset.sum_le_sum (fun b hb ↦ (hPQ.2 b (Finset.mem_filter.mp hb).1).1)
    have hu :
        (∑ b ∈ middle, (b.weight + 1)) ≤
          ∑ b ∈ middle, ((∑ a ∈ pieces b, a.weight) + (pieces b).card) :=
      Finset.sum_le_sum (fun b hb ↦ Nat.succ_le_of_lt (hPQ.2 b (Finset.mem_filter.mp hb).1).2)
    have hu' :
        (∑ b ∈ middle, b.weight) + middle.card ≤
          (∑ b ∈ middle, ∑ a ∈ pieces b, a.weight) + ∑ b ∈ middle, (pieces b).card := by
      simpa [Finset.sum_add_distrib] using hu
    change (∑ a ∈ P.val.filter (fun a ↦ a.vertices ⊆ c.vertices), a.weight) ≤ c.weight ∧
      c.weight < (∑ a ∈ P.val.filter (fun a ↦ a.vertices ⊆ c.vertices), a.weight) +
        (P.val.filter (fun a ↦ a.vertices ⊆ c.vertices)).card
    rw [hweight, hcard]
    exact ⟨hlow.trans (hQR.2 c hc).1, (hQR.2 c hc).2.trans_le hu'⟩

private theorem filter_below_eq_singleton (P : Partition G) {a b : Block G}
    (ha : a ∈ P.val) (hvert : a.vertices = b.vertices) :
    P.val.filter (fun u ↦ u.vertices ⊆ b.vertices) = {a} := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, hub⟩
    obtain ⟨x, hx⟩ := u.nonempty
    exact blocks_eq_of_common_vertex P hu ha hx (hvert.symm ▸ hub hx)
  · rintro rfl
    exact ⟨ha, hvert ▸ fun _ hx ↦ hx⟩

private theorem subset_of_refines_both (P Q : Partition G) (hPQ : Refines G P.val Q.val)
    (hQP : Refines G Q.val P.val) : P.val ⊆ Q.val := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := hPQ.1 a ha
  obtain ⟨a', ha', hba'⟩ := hQP.1 b hb
  obtain ⟨x, hx⟩ := a.nonempty
  have haa' := blocks_eq_of_common_vertex P ha' ha (hba' (hab hx)) hx
  have hvert := Finset.Subset.antisymm hab (haa' ▸ hba')
  have hwab := (hPQ.2 b hb).1
  have hwba := (hQP.2 a ha).1
  change (∑ u ∈ P.val.filter (fun u ↦ u.vertices ⊆ b.vertices), u.weight) ≤ b.weight at hwab
  change (∑ u ∈ Q.val.filter (fun u ↦ u.vertices ⊆ a.vertices), u.weight) ≤ a.weight at hwba
  rw [filter_below_eq_singleton P ha hvert, Finset.sum_singleton] at hwab
  rw [filter_below_eq_singleton Q hb hvert.symm, Finset.sum_singleton] at hwba
  have hEq : a = b := Subtype.ext (Prod.ext hvert (Fin.ext (le_antisymm hwab hwba)))
  exact hEq.symm ▸ hb

/-- Mutual refinement forces equality both of the blocks and of their weights. -/
theorem refines_antisymm (P Q : Partition G) (hPQ : Refines G P.val Q.val)
    (hQP : Refines G Q.val P.val) : P = Q :=
  Subtype.ext <| Finset.Subset.antisymm (subset_of_refines_both P Q hPQ hQP)
    (subset_of_refines_both Q P hQP hPQ)

/-- A singleton has the unique possible weight zero. -/
def singletonBlock (G : SimpleGraph V) (x : V) : Block G := by
  refine ⟨({x}, 0), by simp, ?_⟩
  refine { nonempty := ⟨⟨x, by simp⟩⟩, preconnected := ?_ }
  intro u v
  have huv : u = v := by
    apply Subtype.ext
    have hu : u.val = x := by simpa using u.property
    have hv : v.val = x := by simpa using v.property
    exact hu.trans hv.symm
  subst v
  exact SimpleGraph.Reachable.rfl

@[simp] theorem singletonBlock_vertices (x : V) : (singletonBlock G x).vertices = {x} := rfl

@[simp] theorem singletonBlock_weight (x : V) : (singletonBlock G x).weight = 0 := rfl

private theorem singletonBlock_injective (G : SimpleGraph V) :
    Function.Injective (singletonBlock G) := by
  intro x y h
  simpa using congrArg (fun a : Block G ↦ a.vertices) h

/-- The underlying partition of the least weighted connected partition. -/
def singletonPartition (G : SimpleGraph V) : Partition G := by
  refine ⟨Finset.univ.image (singletonBlock G), ?_⟩
  intro x
  refine ⟨singletonBlock G x, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp⟩, ?_⟩
  rintro a ⟨ha, hxa⟩
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ha
  have hxy : x = y := by simpa using hxa
  rw [hxy]

/-- The zero-weight singleton partition refines every valid weighted partition. -/
theorem singleton_refines (P : Partition G) : Refines G (singletonPartition G).val P.val := by
  constructor
  · intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb, hxb⟩ := (P.property x).exists
    exact ⟨b, hb, by simpa using hxb⟩
  · intro b _
    have hf : (singletonPartition G).val.filter (fun a ↦ a.vertices ⊆ b.vertices) =
        b.vertices.image (singletonBlock G) := by
      ext a
      simp only [singletonPartition, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, rfl⟩, hx⟩
        exact ⟨x, by simpa using hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, rfl⟩, by simpa using hx⟩
    have hw : (∑ a ∈ b.vertices.image (singletonBlock G), a.weight) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      simp
    have hc := Finset.card_image_of_injective b.vertices (singletonBlock_injective G)
    change (∑ a ∈ (singletonPartition G).val.filter (fun a ↦ a.vertices ⊆ b.vertices),
      a.weight) ≤ b.weight ∧
      b.weight < (∑ a ∈ (singletonPartition G).val.filter (fun a ↦ a.vertices ⊆ b.vertices),
        a.weight) + ((singletonPartition G).val.filter (fun a ↦ a.vertices ⊆ b.vertices)).card
    rw [hf, hw, hc]
    simpa using b.property.1

/-- A weighted partition with the refinement order. The wrapper keeps its
order distinct from the inherited inclusion order on finsets of blocks. -/
structure OrderedPartition (G : SimpleGraph V) where
  partition : Partition G

def orderedPartitionEquiv (G : SimpleGraph V) : OrderedPartition G ≃ Partition G where
  toFun := OrderedPartition.partition
  invFun := OrderedPartition.mk
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

instance orderedPartitionPartialOrder (G : SimpleGraph V) : PartialOrder (OrderedPartition G) where
  le P Q := Refines G P.partition.val Q.partition.val
  le_refl P := refines_refl P.partition
  le_trans P Q R := refines_trans P.partition Q.partition R.partition
  le_antisymm P Q hPQ hQP := (orderedPartitionEquiv G).injective
    (refines_antisymm P.partition Q.partition hPQ hQP)

theorem orderedPartition_le_iff (P Q : OrderedPartition G) :
    P ≤ Q ↔ Refines G P.partition.val Q.partition.val := Iff.rfl

instance orderedPartitionFintype (G : SimpleGraph V) : Fintype (OrderedPartition G) :=
  Fintype.ofEquiv (Partition G) (orderedPartitionEquiv G).symm

instance orderedPartitionOrderBot (G : SimpleGraph V) : OrderBot (OrderedPartition G) where
  bot := ⟨singletonPartition G⟩
  bot_le P := singleton_refines P.partition

instance orderedPartitionLocallyFinite (G : SimpleGraph V) :
    LocallyFiniteOrder (OrderedPartition G) :=
  Fintype.toLocallyFiniteOrder

/-- The sum of the weights on the blocks, used as the polynomial exponent. -/
def totalWeight (P : OrderedPartition G) : ℕ :=
  ∑ a ∈ P.partition.val, a.weight

@[simp] theorem totalWeight_bot (G : SimpleGraph V) : totalWeight (⊥ : OrderedPartition G) = 0 := by
  change (∑ a ∈ Finset.univ.image (singletonBlock G), a.weight) = 0
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
  simp

/-- The paper's Möbius sum over maximal weighted connected partitions. -/
def mobiusPolynomial (G : SimpleGraph V) : Polynomial ℤ :=
  ClusterGraphAudit.Mobius.maximalPolynomial (OrderedPartition G) totalWeight

private theorem edgeless_block_eq_singleton (a : Block (⊥ : SimpleGraph V)) {x : V}
    (hx : x ∈ a.vertices) : a = singletonBlock ⊥ x := by
  have hvert : a.vertices = {x} := by
    ext y
    constructor
    · intro hy
      let f : (⊥ : SimpleGraph V).induce (a.vertices : Set V) →g (⊥ : SimpleGraph V) :=
        ⟨Subtype.val, fun h ↦ h⟩
      have h := (a.property.2.preconnected ⟨y, hy⟩ ⟨x, hx⟩).map f
      exact Finset.mem_singleton.mpr (SimpleGraph.reachable_bot.mp h)
    · intro hy
      rcases Finset.mem_singleton.mp hy with rfl
      exact hx
  have hw : a.weight = 0 := by
    have h : a.weight < a.vertices.card := a.property.1
    rw [hvert, Finset.card_singleton] at h
    omega
  exact Subtype.ext (Prod.ext hvert (Fin.ext hw))

/-- Every block of an edgeless graph is a singleton. -/
theorem orderedPartition_eq_bot_of_edgeless (P : OrderedPartition (⊥ : SimpleGraph V)) : P = ⊥ := by
  apply (orderedPartitionEquiv _).injective
  apply Subtype.ext
  ext a
  change a ∈ P.partition.val ↔ a ∈ Finset.univ.image (singletonBlock (⊥ : SimpleGraph V))
  constructor
  · intro _
    obtain ⟨x, hx⟩ := a.nonempty
    rw [edgeless_block_eq_singleton a hx]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
  · intro ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb, hxb⟩ := (P.partition.property x).exists
    rwa [edgeless_block_eq_singleton b hxb] at hb

/-- For every edgeless graph, the only maximal weighted partition is the
bottom partition, which contributes the constant one. -/
theorem mobiusPolynomial_edgeless : mobiusPolynomial (⊥ : SimpleGraph V) = 1 := by
  let : Subsingleton (OrderedPartition (⊥ : SimpleGraph V)) :=
    ⟨fun a b ↦ (orderedPartition_eq_bot_of_edgeless a).trans
      (orderedPartition_eq_bot_of_edgeless b).symm⟩
  have hmax : IsMax (⊥ : OrderedPartition (⊥ : SimpleGraph V)) := by
    intro a _
    rw [orderedPartition_eq_bot_of_edgeless a]
  unfold mobiusPolynomial ClusterGraphAudit.Mobius.maximalPolynomial
  rw [Fintype.sum_subsingleton _ (⊥ : OrderedPartition (⊥ : SimpleGraph V))]
  simp [hmax]

#print axioms refines_trans
#print axioms refines_antisymm
#print axioms singleton_refines
#print axioms orderedPartition_le_iff
#print axioms totalWeight_bot
#print axioms mobiusPolynomial
#print axioms orderedPartition_eq_bot_of_edgeless
#print axioms mobiusPolynomial_edgeless

end ClusterGraphAudit.WeightedBond
