import Cluster.WeightFibers

/-! Counting an ordinary set partition together with one marked block. -/
noncomputable section
open scoped Classical BigOperators
namespace ClusterGraphAudit.WeightedBond.WeightFibers
variable {V : Type*}

abbrev Marked (s : Finset V) := (Σ P : Finpartition s, ↥P.parts)
abbrev Remainders (s : Finset V) := (Σ u : {u : Finset V // u ⊂ s}, Finpartition u.val)

private theorem diff_fresh {s u : Finset V} (h : u ⊂ s) (R : Finpartition u) :
    s \ u ∉ R.parts := by
  intro hm
  obtain ⟨a, ha, hna⟩ := Finset.exists_of_ssubset h
  exact hna (R.subset hm (Finset.mem_sdiff.mpr ⟨ha, hna⟩))

def markComplement (s : Finset V) (p : Remainders s) : Marked s :=
  ⟨p.2.extendOfLE p.1.property.le, s \ p.1.val, by
    rw [Finpartition.parts_extendOfLE_of_lt _ p.1.property]
    exact Finset.mem_insert_self _ _⟩

private theorem erase_sup (s : Finset V) (P : Finpartition s) (B : ↥P.parts) :
    (P.parts.erase B.val).sup id = s \ B.val := by
  ext x
  simp only [Finset.mem_sup, id_eq, Finset.mem_sdiff]
  constructor
  · rintro ⟨C, hC, hxC⟩
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hC
    exact ⟨P.subset hm hxC, fun hxB ↦ hne (P.eq_of_mem_parts hm B.property hxC hxB)⟩
  · rintro ⟨hxs, hxB⟩
    obtain ⟨C, ⟨hm, hxC⟩, _⟩ := P.existsUnique_mem hxs
    exact ⟨C, Finset.mem_erase.mpr ⟨fun he ↦ hxB (he ▸ hxC), hm⟩, hxC⟩

private def eraseBlock (s : Finset V) (P : Finpartition s) (B : ↥P.parts) :
    Finpartition (s \ B.val) :=
  P.ofSubset (Finset.erase_subset _ _) (erase_sup s P B)

private theorem sdiff_strict (s : Finset V) (P : Finpartition s) (B : ↥P.parts) :
    s \ B.val ⊂ s := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
  intro h
  obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts B.property
  have hm : a ∈ s \ B.val := by rw [h]; exact P.subset B.property ha
  exact (Finset.mem_sdiff.mp hm).2 ha

private theorem diff_diff {s u : Finset V} (h : u ⊆ s) : s \ (s \ u) = u := by
  ext x
  simp only [Finset.mem_sdiff]
  tauto

private theorem mark_inj (s : Finset V) : Function.Injective (markComplement s) := by
  rintro ⟨⟨u, hu⟩, P⟩ ⟨⟨v, hv⟩, Q⟩ he
  have hb : s \ u = s \ v := congrArg (fun m : Marked s ↦ m.2.val) he
  have huv := (diff_diff hu.le).symm.trans ((congrArg (s \ ·) hb).trans (diff_diff hv.le))
  subst v
  have hp := congrArg (fun m : Marked s ↦ m.1.parts) he
  change (P.extendOfLE hu.le).parts = (Q.extendOfLE hu.le).parts at hp
  rw [Finpartition.parts_extendOfLE_of_lt _ hu, Finpartition.parts_extendOfLE_of_lt _ hu] at hp
  have he' := congrArg (fun xs : Finset (Finset V) ↦ xs.erase (s \ u)) hp
  simp only [Finset.erase_insert (diff_fresh hu P), Finset.erase_insert (diff_fresh hu Q)] at he'
  exact congrArg (Sigma.mk (β := fun t : {t : Finset V // t ⊂ s} ↦ Finpartition t.val) ⟨u, hu⟩) (Finpartition.ext he')

private theorem mark_surj (s : Finset V) : Function.Surjective (markComplement s) := by
  rintro ⟨P, B⟩
  let h := sdiff_strict s P B
  let R := eraseBlock s P B
  use ⟨⟨s \ B.val, h⟩, R⟩
  have hd := diff_diff (P.subset B.property)
  have hp : R.extendOfLE h.le = P := by
    apply Finpartition.ext
    rw [Finpartition.parts_extendOfLE_of_lt _ h, hd]
    exact Finset.insert_erase B.property
  apply Sigma.ext hp
  apply (Subtype.heq_iff_coe_eq (fun z ↦ by change z ∈ (R.extendOfLE h.le).parts ↔ z ∈ P.parts; rw [hp])).mpr
  exact hd

def markedEquiv (s : Finset V) : Remainders s ≃ Marked s :=
  Equiv.ofBijective (markComplement s) ⟨mark_inj s, mark_surj s⟩

def partWeight {s : Finset V} (P : Finpartition s) : Polynomial ℤ :=
  ∏ B ∈ P.parts, bracket B.card

def partSum (s : Finset V) (k : ℕ) : Polynomial ℤ :=
  ∑ P : Finpartition s, if P.parts.card = k then partWeight P else 0

variable [Fintype V]

theorem marked_subset_recurrence (s : Finset V) (k : ℕ) :
    (k + 1 : ℕ) • partSum s (k + 1) =
      ∑ u : {u : Finset V // u ⊂ s}, bracket (s \ u.val).card * partSum u.val k := by
  let f (m : Marked s) : Polynomial ℤ :=
    if m.1.parts.card = k + 1 then partWeight m.1 else 0
  have hleft : (∑ m : Marked s, f m) = (k + 1 : ℕ) • partSum s (k + 1) := by
    rw [Fintype.sum_sigma, partSum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro P _
    by_cases h : P.parts.card = k + 1 <;> simp [f, h]
  rw [← hleft, ← (markedEquiv s).sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro u _
  rw [partSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  change (if (P.extendOfLE u.property.le).parts.card = k + 1 then
    partWeight (P.extendOfLE u.property.le) else 0) = _
  rw [partWeight, Finpartition.parts_extendOfLE_of_lt _ u.property,
    Finset.card_insert_of_notMem (diff_fresh u.property P), Finset.prod_insert (diff_fresh u.property P)]
  by_cases h : P.parts.card = k <;> simp [h, partWeight]

/-- The contribution over actual vertex subsets collapses by size. -/
private theorem sum_strict_by_card (s : Finset V) (f : ℕ → Polynomial ℤ) (hf : f s.card = 0) :
    (∑ u : {u : Finset V // u ⊂ s}, f u.val.card) =
      ∑ q ∈ Finset.range s.card, s.card.choose q • f q := by
  have hm (u : Finset V) : u ∈ s.powerset.erase s ↔ u ⊂ s := by
    rw [Finset.mem_erase, Finset.mem_powerset, Finset.ssubset_iff_subset_ne, and_comm]
  rw [← Finset.sum_subtype (s.powerset.erase s) hm (fun u ↦ f u.card)]
  have he := Finset.sum_erase_add (s := s.powerset) (f := fun u ↦ f u.card)
    (Finset.mem_powerset.mpr (Finset.Subset.refl s))
  rw [hf, add_zero] at he
  rw [he, Finset.sum_powerset]
  simp only [Finset.sum_powersetCard, Finset.sum_range_succ, hf, smul_zero, add_zero]

theorem partSum_zero (s : Finset V) :
    partSum s 0 = if s.card = 0 then 1 else 0 := by
  by_cases hs : s = ∅
  · subst s
    change partSum (⊥ : Finset V) 0 = _
    unfold partSum
    rw [Fintype.sum_unique]
    have he : (default : Finpartition (⊥ : Finset V)).parts = ∅ := Finpartition.parts_eq_empty_iff.mpr rfl
    simp [partWeight, he]
  · have hn := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    simp only [hn, if_false, partSum]
    apply Finset.sum_eq_zero
    intro P _
    have hp := P.parts_nonempty hs
    simp [Finset.card_ne_zero.mpr hp]

def W (n k : ℕ) : Polynomial ℤ := partSum (Finset.univ : Finset (Fin n)) k

private theorem marked_by_card (s : Finset V) (k : ℕ) (ih : ∀ u : Finset V, partSum u k = W u.card k) :
    (k + 1 : ℕ) • partSum s (k + 1) =
      ∑ q ∈ Finset.range s.card, s.card.choose q • (bracket (s.card - q) * W q k) := by
  rw [marked_subset_recurrence]
  calc
    _ = ∑ u : {u : Finset V // u ⊂ s}, bracket (s.card - u.val.card) * W u.val.card k := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.card_sdiff_of_subset u.property.le, ih]
    _ = _ := sum_strict_by_card s (fun q ↦ bracket (s.card - q) * W q k) (by rw [Nat.sub_self]; have h0 : bracket 0 = 0 := Finset.sum_of_isEmpty _; rw [h0, zero_mul])

/-- Only the size of the underlying set enters the ordinary weighted partition sum. -/
private theorem partSum_card_zeroUniverse (k : ℕ) : ∀ {V : Type} [Fintype V] (s : Finset V), partSum s k = W s.card k := by
  induction k with
  | zero =>
    intro V _ s
    simp [W, partSum_zero]
  | succ k ih =>
    intro V _ s
    apply nsmul_right_injective (n := k + 1) (by omega)
    change (k + 1) • partSum s (k + 1) = (k + 1) • W s.card (k + 1)
    rw [marked_by_card s k (fun u ↦ ih u)]
    unfold W
    rw [marked_by_card _ k (fun u ↦ ih u)]
    simp [W]

theorem marked_recurrence (n k : ℕ) :
    (k + 1 : ℕ) • W n (k + 1) =
      ∑ q ∈ Finset.range n, n.choose q • (bracket (n - q) * W q k) := by
  simpa only [W, Finset.card_univ, Fintype.card_fin] using
    marked_by_card (Finset.univ : Finset (Fin n)) k (fun u ↦ partSum_card_zeroUniverse k u)

theorem partSum_card (s : Finset V) (k : ℕ) : partSum s k = W s.card k := by
  induction k generalizing s with
  | zero => simp [W, partSum_zero]
  | succ k ih =>
    apply (nsmul_right_inj (show k + 1 ≠ 0 by omega)).mp
    exact (marked_by_card s k ih).trans (marked_recurrence s.card k).symm

end ClusterGraphAudit.WeightedBond.WeightFibers
