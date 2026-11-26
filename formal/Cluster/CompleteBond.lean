import Cluster.BondOrder

/-! Maximal weighted partitions of a nonempty connected graph. -/

noncomputable section

open scoped Classical BigOperators
open Polynomial IncidenceAlgebra

namespace ClusterGraphAudit.WeightedBond

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Whole vertex set with one allowed block weight. -/
def wholeBlock (hG : G.Connected) (w : Fin (Fintype.card V)) : Block G :=
  ⟨(Finset.univ, w.castSucc), by simp, by
    change (G.induce ((Finset.univ : Finset V) : Set V)).Connected
    rw [Finset.coe_univ]
    exact G.induceUnivIso.connected_iff.mpr hG⟩

@[simp] theorem wholeBlock_vertices (hG : G.Connected) (w : Fin (Fintype.card V)) :
    (wholeBlock hG w).vertices = Finset.univ := rfl

@[simp] theorem wholeBlock_weight (hG : G.Connected) (w : Fin (Fintype.card V)) :
    (wholeBlock hG w).weight = w.val := rfl

/-- The one-block weighted partition of the given total weight. -/
def oneBlockPartition (hG : G.Connected) (w : Fin (Fintype.card V)) : OrderedPartition G :=
  ⟨⟨{wholeBlock hG w}, fun x ↦
    ⟨wholeBlock hG w, ⟨Finset.mem_singleton_self _, Finset.mem_univ x⟩,
      fun _ h ↦ Finset.mem_singleton.mp h.1⟩⟩⟩

@[simp] theorem totalWeight_oneBlock (hG : G.Connected) (w : Fin (Fintype.card V)) :
    totalWeight (oneBlockPartition hG w) = w.val := by simp [totalWeight, oneBlockPartition]

/-- A partition refines the specified one-block endpoint exactly when the
extra weight belongs to the allowed range for merging its entire block family. -/
theorem le_oneBlock_iff (P : OrderedPartition G) (hG : G.Connected)
    (w : Fin (Fintype.card V)) :
    P ≤ oneBlockPartition hG w ↔
      totalWeight P ≤ w.val ∧ w.val < totalWeight P + P.partition.val.card := by
  change Refines _ _ {wholeBlock hG w} ↔ _
  simp [Refines, totalWeight]

/-- The masses of the disjoint blocks exhaust the vertex set. -/
theorem sum_block_card (P : OrderedPartition G) :
    ∑ b ∈ P.partition.val, b.vertices.card = Fintype.card V := by
  have hu : P.partition.val.biUnion (fun b ↦ b.vertices) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨b, hb, _⟩ := P.partition.property x
    exact Finset.mem_biUnion.mpr ⟨b, hb⟩
  have hd : (↑P.partition.val : Set (Block G)).PairwiseDisjoint (fun b ↦ b.vertices) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hab ((P.partition.property x).unique ⟨ha, hxa⟩ ⟨hb, hxb⟩)
  rw [← Finset.card_biUnion hd, hu, Finset.card_univ]

theorem mass_add_count_le_card (P : OrderedPartition G) :
    totalWeight P + P.partition.val.card ≤ Fintype.card V := by
  calc
    _ = ∑ b ∈ P.partition.val, (b.weight + 1) := by simp [totalWeight, Finset.sum_add_distrib]
    _ ≤ ∑ b ∈ P.partition.val, b.vertices.card := Finset.sum_le_sum fun b _ ↦ b.property.1
    _ = _ := sum_block_card P

private theorem oneBlock_isMax (hG : G.Connected) (w : Fin (Fintype.card V)) :
    IsMax (oneBlockPartition hG w) := by
  intro Q h
  obtain ⟨b, hb, hfull⟩ := h.1 (wholeBlock hG w) (Finset.mem_singleton_self _)
  have hall (x : V) : x ∈ b.vertices := hfull (Finset.mem_univ x)
  have hQ : Q.partition.val = {b} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hb, fun a ha ↦ ?_⟩
    obtain ⟨x, hx⟩ := a.nonempty
    exact (Q.partition.property x).unique ⟨ha, hx⟩ ⟨hb, hall x⟩
  have hw := h.2 b hb
  change (∑ a ∈ ({wholeBlock hG w} : Finset (Block G)).filter _, a.weight) ≤ b.weight ∧ _ at hw
  have hv : b.vertices = Finset.univ := Finset.eq_univ_of_forall hall
  simp [oneBlockPartition, hv] at hw
  apply (le_oneBlock_iff Q hG w).mpr
  simp [totalWeight, hQ]
  omega

/-- For any connected graph all maximal elements are exactly the one-block
partitions; their labels in Fin(card V) are unique. -/
theorem isMax_iff_existsUnique_oneBlock (hG : G.Connected) (P : OrderedPartition G) :
    IsMax P ↔ ∃! w : Fin (Fintype.card V), P = oneBlockPartition hG w := by
  constructor
  · intro h
    obtain ⟨x⟩ := hG.nonempty
    obtain ⟨b, hb, _⟩ := P.partition.property x
    have hc := Finset.card_pos.mpr (show P.partition.val.Nonempty from ⟨b, hb.1⟩)
    have hm := mass_add_count_le_card P
    let w : Fin (Fintype.card V) := ⟨totalWeight P, by omega⟩
    have hle : P ≤ oneBlockPartition hG w := (le_oneBlock_iff P hG w).mpr ⟨le_rfl, by dsimp [w]; omega⟩
    refine ⟨w, le_antisymm hle (h hle), ?_⟩
    intro u hu
    apply Fin.ext
    change u.val = totalWeight P
    rw [hu, totalWeight_oneBlock]
  · rintro ⟨w, rfl, _⟩
    exact oneBlock_isMax hG w

/-- On a connected graph the original poset Möbius polynomial is exactly the
sum of the one-block interval invariants, one per allowed block weight. -/
theorem mobiusPolynomial_eq_sum_oneBlock (hG : G.Connected) :
    mobiusPolynomial G =
      ∑ w : Fin (Fintype.card V), C (mu ℤ ⊥ (oneBlockPartition hG w)) * X ^ w.val := by
  have hi : Function.Injective (oneBlockPartition hG) := by
    intro u v h
    apply Fin.ext
    simpa using congrArg totalWeight h
  have hs : (Finset.univ.filter (IsMax : OrderedPartition G → Prop)) =
      Finset.univ.image (oneBlockPartition hG) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hp
      obtain ⟨w, hw, _⟩ := (isMax_iff_existsUnique_oneBlock hG P).mp hp
      exact ⟨w, hw.symm⟩
    · rintro ⟨w, rfl⟩
      exact oneBlock_isMax hG w
  unfold mobiusPolynomial ClusterGraphAudit.Mobius.maximalPolynomial
  rw [← Finset.sum_filter, hs, Finset.sum_image hi.injOn]
  simp

/-- Each individual coefficient is the bottom-to-one-block incidence value
for precisely that weight. -/
theorem coeff_mobiusPolynomial_oneBlock (hG : G.Connected) (w : Fin (Fintype.card V)) :
    (mobiusPolynomial G).coeff w.val = mu ℤ ⊥ (oneBlockPartition hG w) := by
  rw [mobiusPolynomial_eq_sum_oneBlock hG, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Fin.val_inj]
  simp

theorem bot_block_count :
    (⊥ : OrderedPartition G).partition.val.card = Fintype.card V := by
  change (Finset.univ.image (singletonBlock G)).card = _
  apply Finset.card_image_of_injective
  intro x y h
  simpa using congrArg (fun b : Block G ↦ b.vertices) h

theorem bot_ne_oneBlock (hG : G.Connected) (hn : 1 < Fintype.card V)
    (w : Fin (Fintype.card V)) : (⊥ : OrderedPartition G) ≠ oneBlockPartition hG w := by
  intro he
  have h := congrArg (fun P : OrderedPartition G ↦ P.partition.val.card) he
  change (⊥ : OrderedPartition G).partition.val.card = ({wholeBlock hG w} : Finset _).card at h
  rw [bot_block_count, Finset.card_singleton] at h
  omega

/-- The literal left Möbius recurrence at each connected one-block endpoint. -/
theorem sum_upper_mu_oneBlock (hG : G.Connected) (w : Fin (Fintype.card V)) :
    (∑ P : OrderedPartition G,
      if totalWeight P ≤ w.val ∧ w.val < totalWeight P + P.partition.val.card
        then mu ℤ P (oneBlockPartition hG w) else 0) =
      if (⊥ : OrderedPartition G) = oneBlockPartition hG w then 1 else 0 := by
  have hs : (Finset.univ.filter fun P : OrderedPartition G ↦
      totalWeight P ≤ w.val ∧ w.val < totalWeight P + P.partition.val.card) =
      Finset.Icc ⊥ (oneBlockPartition hG w) := by
    ext P
    simp [le_oneBlock_iff]
  rw [← Finset.sum_filter, hs, sum_Icc_mu_left]

/-- For at least two vertices the one-block endpoint differs from the bottom,
so the left incidence sum vanishes without an exceptional term. -/
theorem sum_upper_mu_oneBlock_eq_zero (hG : G.Connected) (hn : 1 < Fintype.card V)
    (w : Fin (Fintype.card V)) :
    (∑ P : OrderedPartition G,
      if totalWeight P ≤ w.val ∧ w.val < totalWeight P + P.partition.val.card
        then mu ℤ P (oneBlockPartition hG w) else 0) = 0 := by
  rw [sum_upper_mu_oneBlock, if_neg (bot_ne_oneBlock hG hn w)]

#print axioms coeff_mobiusPolynomial_oneBlock
#print axioms sum_upper_mu_oneBlock_eq_zero
#print axioms isMax_iff_existsUnique_oneBlock
#print axioms mobiusPolynomial_eq_sum_oneBlock
#print axioms sum_upper_mu_oneBlock

end ClusterGraphAudit.WeightedBond

namespace ClusterGraphAudit.CompleteProduct

open scoped BigOperators
variable {R : Type*} [CommRing R]

/-- Basic polynomials for the two-shift finite-difference operator, with
step difference h. Their linear coefficients are the candidate signed products. -/
def deltaBasis (h : R) : ℕ → R → R
  | 0, _ => 1
  | n + 1, x => x * ∏ j ∈ Finset.range n, (x - (n + 1 : R) - (j + 1 : R) * h)

/-- A division-free verification of the lowering identity; it also specializes
in positive characteristic and when the two shifts coincide. -/
theorem deltaBasis_shift (h x : R) (n : ℕ) :
    deltaBasis h (n + 1) (x + 1 + h) - deltaBasis h (n + 1) (x + 1) =
      h * (n + 1 : R) * deltaBasis h n x := by
  cases n with
  | zero => simp [deltaBasis]
  | succ n =>
    let A : ℕ → R := fun j ↦ x - (n + 1 : R) - (j : R) * h
    have left (j : ℕ) : x + 1 + h - ((n + 1 : ℕ) + 1 : R) - (j + 1 : R) * h = A j := by
      dsimp [A]
      push_cast
      ring
    have right (j : ℕ) : x + 1 - ((n + 1 : ℕ) + 1 : R) - (j + 1 : R) * h = A (j+1) := by
      dsimp [A]
      push_cast
      ring
    simp only [deltaBasis, left, right]
    rw [Finset.prod_range_succ' A, Finset.prod_range_succ (fun j ↦ A (j+1))]
    simp only [A, Nat.cast_zero, Nat.cast_succ, zero_mul, sub_zero]
    ring

#print axioms deltaBasis_shift

end ClusterGraphAudit.CompleteProduct
