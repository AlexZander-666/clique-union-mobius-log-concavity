import Cluster.CompleteBond

/-! Upper-interval contraction for a complete graph, with the old block weights retained. -/
noncomputable section
open scoped Classical BigOperators

namespace ClusterGraphAudit.WeightedBond.Contraction


variable {V : Type*} [Fintype V]
abbrev K (X : Type*) := (⊤ : SimpleGraph X)
variable (P : OrderedPartition (K V))
abbrev Atom := ↥P.partition.val

def carrier (s : Finset (Atom P)) : Finset V := s.biUnion fun a ↦ a.val.vertices

def mass (s : Finset (Atom P)) : ℕ := ∑ a ∈ s, a.val.weight

theorem mem_carrier_iff (a : Atom P) {x : V} (hx : x ∈ a.val.vertices)
    (s : Finset (Atom P)) : x ∈ carrier P s ↔ a ∈ s := by
  constructor
  · intro h
    obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp h
    have he : a = b := Subtype.ext ((P.partition.property x).unique ⟨a.property, hx⟩ ⟨b.property, hxb⟩)
    exact he ▸ hb
  · intro ha
    exact Finset.mem_biUnion.mpr ⟨a, ha, hx⟩

theorem carrier_subset {s t : Finset (Atom P)} : carrier P s ⊆ carrier P t ↔ s ⊆ t := by
  constructor
  · intro h a ha
    obtain ⟨x, hx⟩ := a.val.nonempty
    exact (mem_carrier_iff P a hx t).mp (h ((mem_carrier_iff P a hx s).mpr ha))
  · intro h x hx
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨a, h ha, hxa⟩

theorem carrier_card (s : Finset (Atom P)) :
    (carrier P s).card = ∑ a ∈ s, a.val.vertices.card := by
  apply Finset.card_biUnion
  intro a _ b _ h
  apply Finset.disjoint_left.mpr
  intro x ha hb
  exact h (Subtype.ext ((P.partition.property x).unique ⟨a.property, ha⟩ ⟨b.property, hb⟩))

private theorem connectedCarrier {X : Type*} (s : Finset X) (h : s.Nonempty) :
    ((K X).induce (s : Set X)).Connected := by
  let : Nonempty (s : Set X) := ⟨⟨h.choose, h.choose_spec⟩⟩
  have he : (K X).induce (s : Set X) = ⊤ := by
    ext a b
    exact Subtype.val_injective.ne_iff
  rw [he]
  exact SimpleGraph.connected_top

private def mkBlock {X : Type*} [Fintype X] (s : Finset X) (w : ℕ) (h : w < s.card) :
    Block (K X) :=
  ⟨(s, ⟨w, (h.trans_le (Finset.card_le_univ s)).trans (Nat.lt_succ_self _)⟩), h,
    connectedCarrier s (Finset.card_pos.mp (by omega))⟩

/-- Expand a compressed block and add back the old weights of its atoms. -/
def expand (b : Block (K (Atom P))) : Block (K V) :=
  mkBlock (carrier P b.vertices) (mass P b.vertices + b.weight) (by
    have h := Finset.sum_le_sum (s := b.vertices) (fun (a : Atom P) _ ↦ Nat.succ_le_of_lt a.val.property.1)
    have hc : mass P b.vertices + b.vertices.card ≤ (carrier P b.vertices).card := by
      simpa [mass, carrier_card, Nat.succ_eq_add_one, Finset.sum_add_distrib] using h
    have hb : b.weight < b.vertices.card := b.property.1
    omega)

@[simp] theorem expand_vertices (b : Block (K (Atom P))) :
    (expand P b).vertices = carrier P b.vertices := rfl

@[simp] theorem expand_weight (b : Block (K (Atom P))) :
    (expand P b).weight = mass P b.vertices + b.weight := rfl

theorem expand_injective : Function.Injective (expand P) := by
  intro a b he
  have hv : a.vertices = b.vertices := Finset.Subset.antisymm
    ((carrier_subset P).mp (congrArg Block.vertices he).le)
    ((carrier_subset P).mp (congrArg Block.vertices he).ge)
  have hw := congrArg Block.weight he
  simp only [expand_weight, hv, Nat.add_left_cancel_iff] at hw
  exact Subtype.ext (Prod.ext hv (Fin.ext hw))

def expandPartition (R : OrderedPartition (K (Atom P))) : OrderedPartition (K V) := by
  refine ⟨⟨R.partition.val.image (expand P), ?_⟩⟩
  intro x
  obtain ⟨a, ⟨ha, hx⟩, _⟩ := P.partition.property x
  let i : Atom P := ⟨a, ha⟩
  obtain ⟨b, ⟨hb, hi⟩, huniq⟩ := R.partition.property i
  refine ⟨expand P b, ⟨Finset.mem_image_of_mem _ hb, (mem_carrier_iff P i hx _).mpr hi⟩, ?_⟩
  rintro c ⟨hc, hxc⟩
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hc
  exact congrArg (expand P) (huniq b' ⟨hb', (mem_carrier_iff P i hx _).mp hxc⟩)

private def pieces (s : Finset (Atom P)) : Finset (Block (K V)) :=
  s.image Subtype.val

private theorem mem_pieces (s : Finset (Atom P)) (a : Atom P) :
    a.val ∈ pieces P s ↔ a ∈ s := by simp [pieces]

private theorem oldBelow (s : Finset (Atom P)) :
    P.partition.val.filter (fun a ↦ a.vertices ⊆ carrier P s) = pieces P s := by
  ext a
  constructor
  · intro h
    obtain ⟨ha, hsub⟩ := Finset.mem_filter.mp h
    obtain ⟨x, hx⟩ := a.nonempty
    exact (mem_pieces P s ⟨a, ha⟩).mpr ((mem_carrier_iff P ⟨a, ha⟩ hx s).mp (hsub hx))
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨i.property, fun _ hx ↦ (mem_carrier_iff P i hx s).mpr hi⟩

theorem le_expandPartition (R : OrderedPartition (K (Atom P))) : P ≤ expandPartition P R := by
  constructor
  · intro a ha
    obtain ⟨b, ⟨hb, hi⟩, _⟩ := R.partition.property ⟨a, ha⟩
    exact ⟨expand P b, Finset.mem_image_of_mem _ hb, fun _ hx ↦
      (mem_carrier_iff P ⟨a, ha⟩ hx _).mpr hi⟩
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    let parts := P.partition.val.filter (fun a ↦ a.vertices ⊆ carrier P c.vertices)
    change (∑ a ∈ parts, a.weight) ≤ mass P c.vertices + c.weight ∧
      mass P c.vertices + c.weight < (∑ a ∈ parts, a.weight) + parts.card
    unfold parts
    rw [oldBelow P c.vertices]
    simp only [pieces, Finset.sum_image Subtype.val_injective.injOn,
      Finset.card_image_of_injective _ Subtype.val_injective]
    change mass P c.vertices ≤ mass P c.vertices + c.weight ∧ _
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left c.property.1 _⟩


private abbrev Support {X : Type*} [Fintype X] (R T : OrderedPartition (K X)) :=
  ∀ a ∈ R.partition.val, ∃ b ∈ T.partition.val, a.vertices ⊆ b.vertices

private theorem support_expand_iff (R T : OrderedPartition (K (Atom P))) :
    Support (expandPartition P R) (expandPartition P T) ↔ Support R T := by
  constructor
  · intro h a ha
    obtain ⟨b, hb, hab⟩ := h (expand P a) (Finset.mem_image_of_mem _ ha)
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨c, hc, (carrier_subset P).mp hab⟩
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c, hc, hac⟩ := h a ha
    exact ⟨expand P c, Finset.mem_image_of_mem _ hc, (carrier_subset P).mpr hac⟩

private abbrev below {X : Type*} [Fintype X] (R : OrderedPartition (K X)) (c : Block (K X)) :=
  R.partition.val.filter fun a ↦ a.vertices ⊆ c.vertices

private theorem mem_below {X : Type*} [Fintype X] {R : OrderedPartition (K X)} {c a : Block (K X)} :
    a ∈ below R c ↔ a ∈ R.partition.val ∧ a.vertices ⊆ c.vertices := Finset.mem_filter

private theorem mass_group (R T : OrderedPartition (K (Atom P))) (hs : Support R T)
    (c : Block (K (Atom P))) (hc : c ∈ T.partition.val) :
    ∑ a ∈ below R c, mass P a.vertices = mass P c.vertices := by
  have hu : (below R c).biUnion (fun b ↦ b.vertices) = c.vertices := by
    ext i
    constructor
    · intro hi
      obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.mp hi
      exact (mem_below.mp ha).2 hia
    · intro hi
      obtain ⟨a, ⟨ha, hia⟩, _⟩ := R.partition.property i
      obtain ⟨c', hc', hac'⟩ := hs a ha
      have he := (T.partition.property i).unique ⟨hc', hac' hia⟩ ⟨hc, hi⟩
      exact Finset.mem_biUnion.mpr ⟨a, mem_below.mpr ⟨ha, he ▸ hac'⟩, hia⟩
  have hd : (↑(below R c) : Set (Block (K (Atom P)))).PairwiseDisjoint (fun b ↦ b.vertices) := by
    intro a ha b hb h
    apply Finset.disjoint_left.mpr
    intro i hia hib
    exact h ((R.partition.property i).unique ⟨(mem_below.mp ha).1, hia⟩
      ⟨(mem_below.mp hb).1, hib⟩)
  unfold mass
  rw [← hu, Finset.sum_biUnion hd]

private theorem below_expand (R : OrderedPartition (K (Atom P))) (c : Block (K (Atom P))) :
    below (expandPartition P R) (expand P c) = (below R c).image (expand P) := by
  ext b
  simp only [below, expandPartition, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hac⟩
    exact ⟨a, ⟨ha, (carrier_subset P).mp hac⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hac⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, (carrier_subset P).mpr hac⟩

private abbrev WeightCondition {X : Type*} [Fintype X] (R : OrderedPartition (K X))
    (c : Block (K X)) :=
  (∑ b ∈ below R c, b.weight) ≤ c.weight ∧ c.weight < (∑ b ∈ below R c, b.weight) + (below R c).card

private theorem weightCondition_expand (R T : OrderedPartition (K (Atom P))) (hs : Support R T)
    (c : Block (K (Atom P))) (hc : c ∈ T.partition.val) :
    WeightCondition (expandPartition P R) (expand P c) ↔ WeightCondition R c := by
  unfold WeightCondition
  rw [below_expand P R c, Finset.sum_image (expand_injective P).injOn,
    Finset.card_image_of_injective _ (expand_injective P)]
  simp only [expand_weight, Finset.sum_add_distrib, mass_group P R T hs c hc, Nat.add_assoc,
    Nat.add_le_add_iff_left, Nat.add_lt_add_iff_left]

theorem expandPartition_le_iff (R T : OrderedPartition (K (Atom P))) :
    expandPartition P R ≤ expandPartition P T ↔ R ≤ T := by
  constructor
  · intro h
    have hs := (support_expand_iff P R T).mp h.1
    exact ⟨hs, fun c hc ↦ (weightCondition_expand P R T hs c hc).mp
      (h.2 (expand P c) (Finset.mem_image_of_mem _ hc))⟩
  · intro h
    refine ⟨(support_expand_iff P R T).mpr h.1, ?_⟩
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    exact (weightCondition_expand P R T h.1 c hc).mpr (h.2 c hc)


private def within (c : Block (K V)) : Finset (Atom P) :=
  Finset.univ.filter fun i ↦ i.val.vertices ⊆ c.vertices

private theorem mem_within (c : Block (K V)) (i : Atom P) :
    i ∈ within P c ↔ i.val.vertices ⊆ c.vertices := by simp [within]

private theorem carrier_within (Q : OrderedPartition (K V)) (h : P ≤ Q)
    (c : ↥Q.partition.val) : carrier P (within P c.val) = c.val.vertices := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact (mem_within P c.val i).mp hi hxi
  · intro hx
    obtain ⟨a, ⟨ha, hxa⟩, _⟩ := P.partition.property x
    obtain ⟨b, hb, hab⟩ := h.1 a ha
    have he := (Q.partition.property x).unique ⟨hb, hab hxa⟩ ⟨c.property, hx⟩
    exact (mem_carrier_iff P ⟨a, ha⟩ hxa _).mpr ((mem_within P _ _).mpr (he ▸ hab))

private theorem weight_within (Q : OrderedPartition (K V)) (h : P ≤ Q)
    (c : ↥Q.partition.val) :
    mass P (within P c.val) ≤ c.val.weight ∧
      c.val.weight < mass P (within P c.val) + (within P c.val).card := by
  let U := below P c.val
  have hf : U = pieces P (within P c.val) := by
    change (P.partition.val.filter fun a ↦ a.vertices ⊆ c.val.vertices) = _
    conv_lhs => rw [← carrier_within P Q h c]
    exact oldBelow P _
  have hw := h.2 c.val c.property
  change (∑ a ∈ U, a.weight) ≤ c.val.weight ∧ c.val.weight < (∑ a ∈ U, a.weight) + U.card at hw
  rw [hf] at hw
  simpa [pieces, mass, Finset.sum_image Subtype.val_injective.injOn,
    Finset.card_image_of_injective] using hw

/-- On an upper block subtract the total of the weights of its old blocks. -/
def compress (Q : OrderedPartition (K V)) (h : P ≤ Q) (c : ↥Q.partition.val) :
    Block (K (Atom P)) :=
  mkBlock (within P c.val) (c.val.weight - mass P (within P c.val)) (by
    have hw := weight_within P Q h c
    omega)

theorem expand_compress (Q : OrderedPartition (K V)) (h : P ≤ Q) (c : ↥Q.partition.val) :
    expand P (compress P Q h c) = c.val := by
  apply Subtype.ext
  apply Prod.ext
  · exact carrier_within P Q h c
  · apply Fin.ext
    change mass P (within P c.val) + (c.val.weight - mass P (within P c.val)) = c.val.weight
    have hw := (weight_within P Q h c).1
    omega

def compressPartition (Q : OrderedPartition (K V)) (h : P ≤ Q) : OrderedPartition (K (Atom P)) := by
  refine ⟨⟨Finset.univ.image (compress P Q h), ?_⟩⟩
  intro i
  obtain ⟨c, hc, hic⟩ := h.1 i.val i.property
  refine ⟨compress P Q h ⟨c, hc⟩, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
    (mem_within P _ _).mpr hic⟩, ?_⟩
  rintro d ⟨hd, hid⟩
  obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨x, hx⟩ := i.val.nonempty
  have he := (Q.partition.property x).unique
    ⟨c'.property, (mem_within P _ i).mp hid hx⟩ ⟨hc, hic hx⟩
  exact congrArg (compress P Q h) (Subtype.ext he)

theorem expand_compressPartition (Q : OrderedPartition (K V)) (h : P ≤ Q) :
    expandPartition P (compressPartition P Q h) = Q := by
  apply (orderedPartitionEquiv _).injective
  apply Subtype.ext
  ext b
  change b ∈ (Finset.univ.image (compress P Q h)).image (expand P) ↔ b ∈ Q.partition.val
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d, ⟨c, rfl⟩, rfl⟩
    simpa only [expand_compress] using c.property
  · intro hb
    exact ⟨_, ⟨⟨b, hb⟩, rfl⟩, expand_compress P Q h ⟨b, hb⟩⟩

/-- The complete weighted bond poset on the old blocks is order-isomorphic to
the whole principal filter of the original weighted partition. -/
def upperOrderIso : OrderedPartition (K (Atom P)) ≃o Set.Ici P where
  toFun R := ⟨expandPartition P R, le_expandPartition P R⟩
  invFun Q := compressPartition P Q.val Q.property
  left_inv R := by
    have he := expand_compressPartition P (expandPartition P R) (le_expandPartition P R)
    exact le_antisymm ((expandPartition_le_iff P _ _).mp he.le)
      ((expandPartition_le_iff P _ _).mp he.ge)
  right_inv Q := Subtype.ext (expand_compressPartition P Q.val Q.property)
  map_rel_iff' := fun {R T} ↦ expandPartition_le_iff P R T


@[simp] theorem expandPartition_bot :
    expandPartition P (⊥ : OrderedPartition (K (Atom P))) = P :=
  congrArg Subtype.val (upperOrderIso P).map_bot

theorem expandPartition_injective : Function.Injective (expandPartition P) := by
  intro R T h
  exact le_antisymm ((expandPartition_le_iff P _ _).mp h.le) ((expandPartition_le_iff P _ _).mp h.ge)

private theorem expand_lt_iff (R T : OrderedPartition (K (Atom P))) :
    expandPartition P R < expandPartition P T ↔ R < T := by
  simp only [lt_iff_le_not_ge, expandPartition_le_iff]

/-- Intersections with a principal ideal give the ordinary closed-interval version. -/
def closedOrderIso (R : OrderedPartition (K (Atom P))) :
    Set.Icc (⊥ : OrderedPartition (K (Atom P))) R ≃o Set.Icc P (expandPartition P R) where
  toFun a := ⟨expandPartition P a.val, le_expandPartition P a.val,
    (expandPartition_le_iff P _ _).mpr a.property.2⟩
  invFun b := ⟨compressPartition P b.val b.property.1, bot_le,
    (expandPartition_le_iff P _ _).mp (by rw [expand_compressPartition]; exact b.property.2)⟩
  left_inv a := Subtype.ext <| expandPartition_injective P (expand_compressPartition P _ _)
  right_inv b := Subtype.ext (expand_compressPartition P _ _)
  map_rel_iff' := fun {_ _} ↦ expandPartition_le_iff P _ _

private theorem image_Ico (R T : OrderedPartition (K (Atom P))) :
    (Finset.Ico R T).image (expandPartition P) = Finset.Ico (expandPartition P R) (expandPartition P T) := by
  ext Q
  simp only [Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨S, ⟨hRS, hST⟩, rfl⟩
    exact ⟨(expandPartition_le_iff P _ _).mpr hRS, (expand_lt_iff P _ _).mpr hST⟩
  · rintro ⟨hRQ, hQT⟩
    have hPQ := (le_expandPartition P R).trans hRQ
    let S := compressPartition P Q hPQ
    have he : expandPartition P S = Q := expand_compressPartition P Q hPQ
    exact ⟨S, ⟨(expandPartition_le_iff P _ _).mp (he ▸ hRQ),
      (expand_lt_iff P _ _).mp (he ▸ hQT)⟩, he⟩

/-- Incidence Möbius values are preserved in the ambient posets, without
postulating a transport law for incidence algebras. -/
theorem mu_expand (R T : OrderedPartition (K (Atom P))) :
    IncidenceAlgebra.mu ℤ (expandPartition P R) (expandPartition P T) =
      IncidenceAlgebra.mu ℤ R T := by
  induction T using WellFoundedLT.induction with
  | ind T ih =>
    by_cases h : R = T
    · simp [h]
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (fun he ↦ h (expandPartition_injective P he)),
        IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne h, ← image_Ico P R T,
        Finset.sum_image (expandPartition_injective P).injOn]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun S hS ↦ ih S (Finset.mem_Ico.mp hS).2)

@[simp] theorem carrier_univ : carrier P Finset.univ = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  obtain ⟨a, ⟨ha, hx⟩, _⟩ := P.partition.property x
  exact (mem_carrier_iff P ⟨a, ha⟩ hx _).mpr (Finset.mem_univ _)

@[simp] theorem mass_univ : mass P Finset.univ = totalWeight P := by
  exact Finset.sum_attach _ Block.weight

/-- Weight of the one-block endpoint after contraction. -/
def residualWeight (hV : (K V).Connected) (w : Fin (Fintype.card V))
    (h : P ≤ oneBlockPartition hV w) : Fin (Fintype.card (Atom P)) := by
  refine ⟨w.val - totalWeight P, ?_⟩
  have hw := (le_oneBlock_iff P hV w).mp h
  rw [Fintype.card_coe]
  omega

theorem expand_oneBlock (hV : (K V).Connected) (hA : (K (Atom P)).Connected)
    (w : Fin (Fintype.card V)) (h : P ≤ oneBlockPartition hV w) :
    expandPartition P (oneBlockPartition hA (residualWeight P hV w h)) = oneBlockPartition hV w := by
  apply (orderedPartitionEquiv _).injective
  apply Subtype.ext
  change ({wholeBlock hA _} : Finset _).image (expand P) = {wholeBlock hV w}
  rw [Finset.image_singleton, Finset.singleton_inj]
  apply Subtype.ext
  apply Prod.ext
  · exact carrier_univ P
  · apply Fin.ext
    change mass P Finset.univ + (w.val - totalWeight P) = w.val
    rw [mass_univ]
    have hw := ((le_oneBlock_iff P hV w).mp h).1
    omega

/-- The complete-graph upper interval, down to its individual one-block weight. -/
theorem mu_to_oneBlock (hV : (K V).Connected) (hA : (K (Atom P)).Connected)
    (w : Fin (Fintype.card V)) (h : P ≤ oneBlockPartition hV w) :
    IncidenceAlgebra.mu ℤ P (oneBlockPartition hV w) =
      (mobiusPolynomial (K (Atom P))).coeff (w.val - totalWeight P) := by
  have hm := mu_expand P ⊥ (oneBlockPartition hA (residualWeight P hV w h))
  rw [expandPartition_bot, expand_oneBlock] at hm
  exact hm.trans (coeff_mobiusPolynomial_oneBlock hA (residualWeight P hV w h)).symm

theorem connected_atoms (hV : (K V).Connected) : (K (Atom P)).Connected := by
  obtain ⟨x⟩ := hV.nonempty
  obtain ⟨a, ha, _⟩ := P.partition.property x
  let : Nonempty (Atom P) := ⟨⟨a, ha.1⟩⟩
  exact SimpleGraph.connected_top

/-- The original left incidence recurrence after replacing each upper interval
with the correctly shifted coefficient on its actual finite block set. -/
theorem sum_contracted_coefficients (hV : (K V).Connected) (hn : 1 < Fintype.card V)
    (w : Fin (Fintype.card V)) :
    (∑ Q : OrderedPartition (K V),
      if totalWeight Q ≤ w.val ∧ w.val < totalWeight Q + Q.partition.val.card then
        (mobiusPolynomial (K (Atom Q))).coeff (w.val - totalWeight Q) else 0) = 0 := by
  refine Eq.trans ?_ (sum_upper_mu_oneBlock_eq_zero hV hn w)
  apply Finset.sum_congr rfl
  intro Q _
  split_ifs with hw
  · exact (mu_to_oneBlock Q hV (connected_atoms Q hV) w ((le_oneBlock_iff Q hV w).mpr hw)).symm
  · rfl

/-- Proposition 2.2(2) of the weighted partition paper for actual closed
intervals, with the residual weight on the original set of blocks. -/
def oneBlockIntervalIso (hV : (K V).Connected) (w : Fin (Fintype.card V))
    (h : P ≤ oneBlockPartition hV w) :
    Set.Icc (⊥ : OrderedPartition (K (Atom P)))
        (oneBlockPartition (connected_atoms P hV) (residualWeight P hV w h)) ≃o
      Set.Icc P (oneBlockPartition hV w) :=
  (closedOrderIso P _).trans (OrderIso.setCongr _ _
    (congrArg (Set.Icc P) (expand_oneBlock P hV (connected_atoms P hV) w h)))

private theorem coeff_above_card {X : Type*} [Fintype X] (hX : (K X).Connected) {k : ℕ}
    (hk : Fintype.card X ≤ k) : (mobiusPolynomial (K X)).coeff k = 0 := by
  rw [mobiusPolynomial_eq_sum_oneBlock hX, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro w _
  rw [Polynomial.coeff_C_mul_X_pow, if_neg]
  exact (w.isLt.trans_le hk).ne'

private theorem coeff_shift (hV : (K V).Connected) (k : ℕ) :
    (Polynomial.X ^ totalWeight P * mobiusPolynomial (K (Atom P))).coeff k =
      if totalWeight P ≤ k ∧ k < totalWeight P + P.partition.val.card then
        (mobiusPolynomial (K (Atom P))).coeff (k - totalWeight P) else 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  by_cases h : totalWeight P ≤ k
  · rw [if_pos h]
    by_cases h' : k < totalWeight P + P.partition.val.card
    · rw [if_pos ⟨h, h'⟩]
    · rw [if_neg (fun hh ↦ h' hh.2)]
      apply coeff_above_card (connected_atoms P hV)
      rw [Fintype.card_coe]
      omega
  · rw [if_neg h, if_neg (fun hh ↦ h hh.1)]

/-- Polynomial form of the original Möbius triangular sum, still indexed
by the actual weighted partitions and their actual finite sets of blocks. -/
theorem weighted_partition_recurrence (hV : (K V).Connected) (hn : 1 < Fintype.card V) :
    (∑ Q : OrderedPartition (K V), Polynomial.X ^ totalWeight Q *
      mobiusPolynomial (K (Atom Q))) = 0 := by
  ext k
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, coeff_shift _ hV]
  by_cases hk : k < Fintype.card V
  · exact sum_contracted_coefficients hV hn ⟨k, hk⟩
  · apply Finset.sum_eq_zero
    intro Q _
    apply if_neg
    have hm := mass_add_count_le_card Q
    omega

#print axioms oneBlockIntervalIso
#print axioms weighted_partition_recurrence
#print axioms sum_contracted_coefficients
#print axioms upperOrderIso
#print axioms closedOrderIso
#print axioms mu_expand
#print axioms mu_to_oneBlock
end ClusterGraphAudit.WeightedBond.Contraction
