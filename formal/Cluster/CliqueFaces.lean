import Cluster.Tubings
import Cluster.EulerianInsertion

/-! Proper tubings of a complete graph are chains in the proper Boolean lattice. -/

noncomputable section
open scoped Classical BigOperators

namespace ClusterGraphAudit.CliqueFaces

open SimpleGraph Tubings EulerianInsertion

section ProperChains

variable (V : Type*) [Fintype V]

/-- The proper nonempty subsets of the vertices, with the full set omitted. -/
abbrev ProperSubset := {S : Finset V // S.Nonempty ∧ S ≠ Finset.univ}

/-- A chain of distinct proper nonempty subsets ordered by inclusion. -/
def ProperChain := {c : Finset (ProperSubset V) //
  (c : Set (ProperSubset V)).Pairwise (fun A B ↦ A.val ⊆ B.val ∨ B.val ⊆ A.val)}

instance : Fintype (ProperChain V) := by
  unfold ProperChain
  exact Fintype.ofFinite _

omit [Fintype V] in
private theorem component_supp (c : (⊤ : SimpleGraph V).ConnectedComponent) :
    c.supp = Set.univ := by
  obtain ⟨v, rfl⟩ := c.exists_rep
  let : Nonempty V := ⟨v⟩
  exact Set.eq_univ_of_forall fun w ↦ ConnectedComponent.sound (connected_top.preconnected w v)

/-- Proper tubes of a clique retain exactly their subsets of vertices. -/
def tubeEquiv : Tube (⊤ : SimpleGraph V) ≃ ProperSubset V where
  toFun T := by
    refine ⟨T.val.toFinite.toFinset, ⟨?_, ?_⟩⟩
    · obtain ⟨v⟩ := T.property.1.nonempty
      exact ⟨v.val, T.val.toFinite.mem_toFinset.mpr v.property⟩
    · obtain ⟨c, h⟩ := T.property.2
      rw [component_supp V c] at h
      intro he
      exact (Set.ssubset_iff_subset_ne.mp h).2
        (by simpa using congrArg (fun s : Finset V ↦ (s : Set V)) he)
  invFun S := by
    refine ⟨(S.val : Set V), ?_, ?_⟩
    · obtain ⟨v, hv⟩ := S.property.1
      let : Nonempty ((S.val : Set V)) := ⟨⟨v, hv⟩⟩
      rw [induce_top]
      exact connected_top
    · obtain ⟨v, _⟩ := S.property.1
      let c := (⊤ : SimpleGraph V).connectedComponentMk v
      refine ⟨c, ?_⟩
      rw [component_supp V c, Set.ssubset_iff_subset_ne]
      exact ⟨Set.subset_univ _, fun he ↦ S.property.2 (Finset.coe_eq_univ.mp he)⟩
  left_inv T := Subtype.ext T.val.toFinite.coe_toFinset
  right_inv S := by
    apply Subtype.ext
    ext x
    apply Set.Finite.mem_toFinset

omit [Fintype V] in
private theorem compatible_iff_nested (A B : Tube (⊤ : SimpleGraph V)) :
    Compatible (⊤ : SimpleGraph V) A.val B.val ↔ A.val ⊆ B.val ∨ B.val ⊆ A.val := by
  constructor
  · rintro (h | h | ⟨hdis, h⟩)
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨a⟩ := A.property.1.nonempty
      obtain ⟨b⟩ := B.property.1.nonempty
      exfalso
      apply h a.property b.property
      exact (top_adj _ _).mpr fun he ↦ Set.disjoint_left.mp hdis a.property (he.symm ▸ b.property)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

private theorem compatible_iff {A B : Tube (⊤ : SimpleGraph V)} :
    Compatible (⊤ : SimpleGraph V) A.val B.val ↔
      (tubeEquiv V A).val ⊆ (tubeEquiv V B).val ∨ (tubeEquiv V B).val ⊆ (tubeEquiv V A).val := by
  rw [compatible_iff_nested V]
  change _ ↔ A.val.toFinite.toFinset ⊆ B.val.toFinite.toFinset ∨
    B.val.toFinite.toFinset ⊆ A.val.toFinite.toFinset
  simp only [Set.Finite.toFinset_subset_toFinset]

/-- Clique tubings are precisely the strict chains in the proper Boolean lattice. -/
def tubingEquiv : Tubing (⊤ : SimpleGraph V) ≃ ProperChain V where
  toFun T := by
    refine ⟨T.val.map (tubeEquiv V).toEmbedding, ?_⟩
    intro A hA B hB hne
    change A ∈ T.val.map (tubeEquiv V).toEmbedding at hA
    change B ∈ T.val.map (tubeEquiv V).toEmbedding at hB
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨U, hU, rfl⟩ := Finset.mem_map.mp hB
    exact (compatible_iff V).mp (T.property hS hU (fun he ↦ hne (congrArg _ he)))
  invFun C := by
    refine ⟨C.val.map (tubeEquiv V).symm.toEmbedding, ?_⟩
    intro A hA B hB hne
    change A ∈ C.val.map (tubeEquiv V).symm.toEmbedding at hA
    change B ∈ C.val.map (tubeEquiv V).symm.toEmbedding at hB
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨U, hU, rfl⟩ := Finset.mem_map.mp hB
    apply (compatible_iff V).mpr
    simpa using C.property hS hU (fun he ↦ hne (congrArg _ he))
  left_inv T := by
    apply Subtype.ext
    ext A
    simp
  right_inv C := by
    apply Subtype.ext
    ext A
    simp

theorem card_tubingEquiv (T : Tubing (⊤ : SimpleGraph V)) :
    (tubingEquiv V T).val.card = T.val.card := Finset.card_map ..

end ProperChains

section Cuts

open Finset Polynomial

variable {n : ℕ}

/-- Positions after the first vertex, identified with possible cuts in a word. -/
private def allowed (n : ℕ) : Finset (Fin (n + 1)) := Ioi 0

@[simp] private theorem card_allowed (n : ℕ) : (allowed n).card = n := by
  simp [allowed]

private def initialSegment (π : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    Finset (Fin (n + 1)) :=
  (Iio j).map π.toEmbedding

@[simp] private theorem mem_prefix {π : Equiv.Perm (Fin (n + 1))} {j x : Fin (n + 1)} :
    x ∈ initialSegment π j ↔ π.symm x < j := by simp [initialSegment, mem_map_equiv]

@[simp] private theorem card_prefix (π : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    (initialSegment π j).card = j.val := by simp [initialSegment, Fin.card_Iio]

private def properPrefix (π : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1))
    (hj : j ∈ allowed n) : ProperSubset (Fin (n + 1)) := by
  refine ⟨initialSegment π j, ?_, ?_⟩
  · apply card_pos.mp
    rw [card_prefix]
    have h : (0 : Fin (n + 1)) < j := mem_Ioi.mp hj
    exact h
  · intro he
    have h := congrArg Finset.card he
    simp at h
    exact j.isLt.ne h

private def prefixEmbedding (π : Equiv.Perm (Fin (n + 1))) (cs : Finset (Fin (n + 1)))
    (hcs : cs ⊆ allowed n) : cs ↪ ProperSubset (Fin (n + 1)) where
  toFun j := properPrefix π j.val (hcs j.property)
  inj' := by
    intro i j h
    apply Subtype.ext
    apply Fin.ext
    have e := congrArg (fun S : ProperSubset _ ↦ S.val.card) h
    change (initialSegment π i.val).card = (initialSegment π j.val).card at e
    simpa using e

private def ofCuts (π : Equiv.Perm (Fin (n + 1))) (cs : Finset (Fin (n + 1)))
    (hcs : cs ⊆ allowed n) : ProperChain (Fin (n + 1)) := by
  refine ⟨cs.attach.map (prefixEmbedding π cs hcs), ?_⟩
  intro S hS T hT _
  change S ∈ cs.attach.map _ at hS
  change T ∈ cs.attach.map _ at hT
  obtain ⟨i, _, rfl⟩ := mem_map.mp hS
  obtain ⟨j, _, rfl⟩ := mem_map.mp hT
  change initialSegment π i.val ⊆ initialSegment π j.val ∨
    initialSegment π j.val ⊆ initialSegment π i.val
  rcases le_total i.val j.val with hl | hr
  · exact Or.inl (fun x hx ↦ mem_prefix.mpr ((mem_prefix.mp hx).trans_le hl))
  · exact Or.inr (fun x hx ↦ mem_prefix.mpr ((mem_prefix.mp hx).trans_le hr))

private theorem mem_ofCuts (π : Equiv.Perm (Fin (n + 1))) (cs : Finset (Fin (n + 1)))
    (hcs : cs ⊆ allowed n) (S : ProperSubset (Fin (n + 1))) :
    S ∈ (ofCuts π cs hcs).val ↔ ∃ j ∈ cs, S.val = initialSegment π j := by
  change S ∈ cs.attach.map (prefixEmbedding π cs hcs) ↔ _
  rw [mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩
    exact ⟨j.val, j.property, rfl⟩
  · rintro ⟨j, hj, he⟩
    exact ⟨⟨j, hj⟩, mem_attach _ _, Subtype.ext he.symm⟩

@[simp] private theorem card_ofCuts (π : Equiv.Perm (Fin (n + 1))) (cs : Finset (Fin (n + 1)))
    (hcs : cs ⊆ allowed n) : (ofCuts π cs hcs).val.card = cs.card := by simp [ofCuts]

/-- A vertex's level is the number of chain members that precede its entry. -/
def level {V : Type*} [Fintype V] (C : ProperChain V) (x : V) : ℕ :=
  (C.val.filter (fun S ↦ x ∉ S.val)).card

theorem level_lt_iff {V : Type*} [Fintype V] (C : ProperChain V) (x y : V) :
    level C x < level C y ↔ ∃ S ∈ C.val, x ∈ S.val ∧ y ∉ S.val := by
  constructor
  · intro h
    obtain ⟨S, hy, hx⟩ := exists_mem_notMem_of_card_lt_card h
    obtain ⟨hS, hy⟩ := mem_filter.mp hy
    exact ⟨S, hS, by simpa [hS] using hx, hy⟩
  · rintro ⟨S, hS, hx, hy⟩
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro T hT
      obtain ⟨hT, ht⟩ := mem_filter.mp hT
      apply mem_filter.mpr
      refine ⟨hT, ?_⟩
      intro hyt
      have hne : T ≠ S := by intro h; exact ht (h.symm ▸ hx)
      rcases C.property hT hS hne with hts | hst
      · exact hy (hts hyt)
      · exact ht (hst hx)
    · intro he
      have hm : S ∈ C.val.filter (fun T ↦ x ∉ T.val) := by
        rw [he]
        exact mem_filter.mpr ⟨hS, hy⟩
      exact (mem_filter.mp hm).2 hx

private def sortedPerm (C : ProperChain (Fin (n + 1))) : Equiv.Perm (Fin (n + 1)) :=
  Tuple.sort (level C)

private def rank (S : ProperSubset (Fin (n + 1))) : Fin (n + 1) :=
  ⟨S.val.card, by
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S.val, S.property.2⟩)⟩

private theorem rank_allowed (S : ProperSubset (Fin (n + 1))) : rank S ∈ allowed n :=
  mem_Ioi.mpr (card_pos.mpr S.property.1)

private theorem canonical_prefix (C : ProperChain (Fin (n + 1)))
    {S : ProperSubset (Fin (n + 1))} (hS : S ∈ C.val) :
    S.val = initialSegment (sortedPerm C) (rank S) := by
  let π := sortedPerm C
  have hcard : (initialSegment π (rank S)).card = S.val.card := card_prefix _ _
  by_contra hn
  have hsub₁ : ¬S.val ⊆ initialSegment π (rank S) :=
    fun h ↦ hn (eq_of_subset_of_card_le h hcard.le)
  have hsub₂ : ¬initialSegment π (rank S) ⊆ S.val :=
    fun h ↦ hn (eq_of_subset_of_card_le h hcard.ge).symm
  obtain ⟨x, hx, hxp⟩ := Finset.not_subset.mp hsub₁
  obtain ⟨y, hyp, hy⟩ := Finset.not_subset.mp hsub₂
  have hxy := (level_lt_iff C x y).mpr ⟨S, hS, hx, hy⟩
  have hpos : π.symm y ≤ π.symm x :=
    (mem_prefix.mp hyp).le.trans (le_of_not_gt (mt mem_prefix.mpr hxp))
  have hmono := Tuple.monotone_sort (level C) hpos
  change level C (π (π.symm y)) ≤ level C (π (π.symm x)) at hmono
  simp only [Equiv.apply_symm_apply] at hmono
  exact hxy.not_ge hmono

private def rankCuts (C : ProperChain (Fin (n + 1))) : Finset (Fin (n + 1)) := C.val.image rank

private theorem rankCuts_allowed (C : ProperChain (Fin (n + 1))) : rankCuts C ⊆ allowed n := by
  intro j hj
  obtain ⟨S, _, rfl⟩ := mem_image.mp hj
  exact rank_allowed S

private theorem descents_allowed (π : Equiv.Perm (Fin (n + 1))) :
    rightDescents π ⊆ allowed n := by
  intro j hj
  obtain ⟨i, hij, _⟩ := (mem_rightDescents π j).mp hj
  apply mem_Ioi.mpr
  change 0 < j.val
  omega

private theorem descents_rankCuts (C : ProperChain (Fin (n + 1))) :
    rightDescents (sortedPerm C) ⊆ rankCuts C := by
  let π := sortedPerm C
  have hsort := Tuple.eq_sort_iff.mp (show π = Tuple.sort (level C) from rfl)
  intro j hj
  obtain ⟨i, hij, hd⟩ := (mem_rightDescents π j).mp hj
  have hlt : i < j := by change i.val < j.val; omega
  have hlev : level C (π i) < level C (π j) := by
    refine lt_of_le_of_ne (hsort.1 hlt.le) ?_
    intro he
    exact hd.not_gt (hsort.2 i j hlt he)
  obtain ⟨S, hS, hi, hnj⟩ := (level_lt_iff C (π i) (π j)).mp hlev
  rw [canonical_prefix C hS] at hi hnj
  change π i ∈ initialSegment π (rank S) at hi
  change π j ∉ initialSegment π (rank S) at hnj
  have hi' : i.val < (rank S).val := by simpa using hi
  have hj' : ¬j.val < (rank S).val := by simpa using hnj
  exact mem_image.mpr ⟨S, hS, Fin.ext (by omega)⟩

private theorem recover_chain (C : ProperChain (Fin (n + 1))) :
    ofCuts (sortedPerm C) (rankCuts C) (rankCuts_allowed C) = C := by
  apply Subtype.ext
  ext S
  rw [mem_ofCuts]
  constructor
  · rintro ⟨j, hj, he⟩
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hj
    have hst : S = T := Subtype.ext (he.trans (canonical_prefix C hT).symm)
    exact hst.symm ▸ hT
  · intro hS
    exact ⟨rank S, mem_image.mpr ⟨S, hS, rfl⟩, canonical_prefix C hS⟩

private theorem recover_cuts (π : Equiv.Perm (Fin (n + 1))) (cs : Finset (Fin (n + 1)))
    (hcs : cs ⊆ allowed n) : rankCuts (ofCuts π cs hcs) = cs := by
  ext j
  constructor
  · intro hj
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hj
    obtain ⟨k, hk, he⟩ := (mem_ofCuts π cs hcs S).mp hS
    have hcard := congrArg Finset.card he
    rw [card_prefix] at hcard
    have e : rank S = k := Fin.ext hcard
    exact e ▸ hk
  · intro hj
    let S := properPrefix π j (hcs hj)
    have hcard : (rank S).val = j.val := card_prefix π j
    exact mem_image.mpr ⟨S, (mem_ofCuts π cs hcs S).mpr ⟨j, hj, rfl⟩, Fin.ext hcard⟩

private theorem recover_permutation (π : Equiv.Perm (Fin (n + 1)))
    (cs : Finset (Fin (n + 1))) (hcs : cs ⊆ allowed n) (hd : rightDescents π ⊆ cs) :
    sortedPerm (ofCuts π cs hcs) = π := by
  let C := ofCuts π cs hcs
  symm
  apply Tuple.eq_sort_iff'.mpr
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  change toLex (level C (π i.castSucc), π i.castSucc) < toLex (level C (π i.succ), π i.succ)
  apply Prod.Lex.toLex_lt_toLex.mpr
  have hm : level C (π i.castSucc) ≤ level C (π i.succ) := by
    by_contra! hl
    obtain ⟨S, hS, hy, hx⟩ := (level_lt_iff C (π i.succ) (π i.castSucc)).mp hl
    obtain ⟨j, _, hj⟩ := (mem_ofCuts π cs hcs S).mp hS
    rw [hj] at hy hx
    have hy' : i.succ < j := by simpa using hy
    have hx' : ¬i.castSucc < j := by simpa using hx
    exact hx' (i.castSucc_lt_succ.trans hy')
  rcases hm.eq_or_lt with he | hl
  · refine Or.inr ⟨he, ?_⟩
    by_contra! hbad
    have hne : π i.succ ≠ π i.castSucc := π.injective.ne i.castSucc_lt_succ.ne'
    have hdesc := lt_of_le_of_ne hbad hne
    have hk : i.succ ∈ cs := hd ((mem_rightDescents π _).mpr ⟨i.castSucc, rfl, hdesc⟩)
    let S := properPrefix π i.succ (hcs hk)
    have hs : S ∈ C.val := (mem_ofCuts π cs hcs S).mpr ⟨i.succ, hk, rfl⟩
    have hsep := (level_lt_iff C (π i.castSucc) (π i.succ)).mpr ⟨S, hs, by
      change π i.castSucc ∈ initialSegment π i.succ
      simp, by
      change π i.succ ∉ initialSegment π i.succ
      simp⟩
    exact hsep.ne he
  · exact Or.inl hl

/-- A permutation together with a set of omitted cuts, none of which are descents. -/
private abbrev MarkedPerm (n : ℕ) :=
  Σ π : Equiv.Perm (Fin (n + 1)), {M : Finset (Fin (n + 1)) // M ⊆ allowed n \ rightDescents π}

private theorem omitted_subset {π : Equiv.Perm (Fin (n + 1))}
    {M : Finset (Fin (n + 1))} (hM : M ⊆ allowed n \ rightDescents π) : M ⊆ allowed n :=
  fun _ hj ↦ (mem_sdiff.mp (hM hj)).1

private theorem retained_descents {π : Equiv.Perm (Fin (n + 1))}
    {M : Finset (Fin (n + 1))} (hM : M ⊆ allowed n \ rightDescents π) :
    rightDescents π ⊆ allowed n \ M := by
  intro j hj
  exact mem_sdiff.mpr ⟨descents_allowed π hj, fun hm ↦ (mem_sdiff.mp (hM hm)).2 hj⟩

/-- Sort consecutively by entry level and vertex label. The chosen prefix ranks determine which
    cuts are retained. An omitted cut joins two vertices in the same increasing block. -/
private def encoding (n : ℕ) : ProperChain (Fin (n + 1)) ≃ MarkedPerm n where
  toFun C := ⟨sortedPerm C, ⟨allowed n \ rankCuts C, by
    intro j hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1, fun h ↦ (mem_sdiff.mp hj).2 (descents_rankCuts C h)⟩⟩⟩
  invFun t := ofCuts t.1 (allowed n \ t.2.val) sdiff_subset
  left_inv C := by
    change ofCuts (sortedPerm C) (allowed n \ (allowed n \ rankCuts C)) _ = C
    simpa only [Finset.sdiff_sdiff_eq_self (rankCuts_allowed C)] using recover_chain C
  right_inv := by
    rintro ⟨π, M, hM⟩
    let C := ofCuts π (allowed n \ M) sdiff_subset
    change (⟨sortedPerm C, ⟨allowed n \ rankCuts C, _⟩⟩ : MarkedPerm n) = ⟨π, ⟨M, hM⟩⟩
    refine Sigma.subtype_ext (recover_permutation π _ sdiff_subset (retained_descents hM)) ?_
    change allowed n \ rankCuts C = M
    rw [show rankCuts C = allowed n \ M from recover_cuts π _ sdiff_subset,
      Finset.sdiff_sdiff_eq_self (omitted_subset hM)]

private theorem card_omitted (t : MarkedPerm n) :
    n - ((encoding n).symm t).val.card = t.2.val.card := by
  change n - (ofCuts t.1 (allowed n \ t.2.val) sdiff_subset).val.card = t.2.val.card
  have hle := card_le_card (omitted_subset t.2.property)
  rw [card_ofCuts, card_sdiff_of_subset (omitted_subset t.2.property), card_allowed]
  rw [card_allowed] at hle
  omega

private theorem sum_omitted (s : Finset (Fin (n + 1))) :
    (∑ M : {M : Finset (Fin (n + 1)) // M ⊆ s}, (X - 1 : Polynomial ℤ) ^ M.val.card) =
      X ^ s.card := by
  rw [← Finset.sum_subtype s.powerset (fun _ ↦ mem_powerset)
    (fun M ↦ (X - 1 : Polynomial ℤ) ^ M.card)]
  simp_rw [← Finset.prod_const]
  rw [← Finset.prod_one_add]
  simp

/-- Reversing the vertex labels exchanges the available cuts with the descent positions. -/
private def reverseValues (n : ℕ) : Equiv.Perm (Equiv.Perm (Fin (n + 1))) where
  toFun π := π.trans Fin.revPerm
  invFun π := π.trans Fin.revPerm
  left_inv π := Equiv.ext fun i ↦ Fin.rev_rev (π i)
  right_inv π := Equiv.ext fun i ↦ Fin.rev_rev (π i)

private theorem reverse_descents (π : Equiv.Perm (Fin (n + 1))) :
    rightDescents (reverseValues n π) = allowed n \ rightDescents π := by
  ext j
  rw [mem_sdiff, mem_rightDescents, mem_rightDescents]
  constructor
  · rintro ⟨i, hij, hi⟩
    have he : (π j).rev < (π i).rev := hi
    have hl := Fin.rev_lt_rev.mp he
    refine ⟨mem_Ioi.mpr (show (0 : Fin (n + 1)) < j from by change 0 < j.val; omega), ?_⟩
    rintro ⟨k, hkj, hk⟩
    have e : k = i := Fin.ext (by omega)
    exact hl.not_gt (e ▸ hk)
  · rintro ⟨hj, hnot⟩
    have hpos : 0 < j.val := show (0 : Fin (n + 1)) < j from mem_Ioi.mp hj
    let i : Fin (n + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hij : i.val + 1 = j.val := by change j.val - 1 + 1 = j.val; omega
    have hne : π i ≠ π j := π.injective.ne (fun h ↦ by rw [h] at hij; omega)
    have hle : π i ≤ π j := le_of_not_gt (fun hl ↦ hnot ⟨i, hij, hl⟩)
    exact ⟨i, hij, Fin.rev_lt_rev.mpr (lt_of_le_of_ne hle hne)⟩

/-- The tubing sum on a nonempty clique is the face-dimension sum over proper subset chains. -/
theorem hPolynomial_eq_sum_chains (n : ℕ) :
    hPolynomial (⊤ : SimpleGraph (Fin (n + 1))) =
      ∑ C : ProperChain (Fin (n + 1)), (X - 1 : Polynomial ℤ) ^ (n - C.val.card) := by
  symm
  apply hPolynomial_of_face_equiv _ (tubingEquiv (Fin (n + 1))).symm
  intro C
  rw [dimension_connected _ connected_top, Nat.card_fin]
  have hcard := card_tubingEquiv _ ((tubingEquiv (Fin (n + 1))).symm C)
  rw [Equiv.apply_symm_apply] at hcard
  rw [hcard]
  omega

private theorem hPolynomial_top_succ (k : ℕ) :
    hPolynomial (⊤ : SimpleGraph (Fin (k + 1))) = eulerian ⟨k + 1, by omega⟩ := by
  rw [hPolynomial_eq_sum_chains]
  calc
    _ = ∑ t : MarkedPerm k, (X - 1 : Polynomial ℤ) ^ t.2.val.card := by
      symm
      apply Fintype.sum_equiv (encoding k).symm
      intro t
      rw [card_omitted]
    _ = ∑ π : Equiv.Perm (Fin (k + 1)), X ^ (allowed k \ rightDescents π).card := by
      rw [show (∑ t : MarkedPerm k, (X - 1 : Polynomial ℤ) ^ t.2.val.card) =
        ∑ π : Equiv.Perm (Fin (k + 1)), ∑ M : {M : Finset (Fin (k + 1)) //
          M ⊆ allowed k \ rightDescents π}, (X - 1 : Polynomial ℤ) ^ M.val.card from
        Fintype.sum_sigma _]
      exact Finset.sum_congr rfl (fun π _ ↦ sum_omitted _)
    _ = eulerian ⟨k + 1, by omega⟩ := by
      unfold eulerian
      apply Fintype.sum_equiv (reverseValues k)
      intro π
      rw [descents_eq_card_right, reverse_descents]

/-- The complete graph's original tubing sum is the Eulerian polynomial. -/
theorem hPolynomial_top (m : Size) :
    hPolynomial (⊤ : SimpleGraph (Fin m.val)) = eulerian m := by
  obtain ⟨m, hm⟩ := m
  cases m with
  | zero => exact (Nat.not_lt_zero _ hm).elim
  | succ k => exact hPolynomial_top_succ k

end Cuts

#print axioms tubeEquiv
#print axioms tubingEquiv
#print axioms card_tubingEquiv
#print axioms hPolynomial_eq_sum_chains
#print axioms encoding
#print axioms hPolynomial_top

end ClusterGraphAudit.CliqueFaces
