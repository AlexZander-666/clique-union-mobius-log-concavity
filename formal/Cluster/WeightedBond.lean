import Mathlib

noncomputable section
open scoped Classical BigOperators
namespace ClusterGraphAudit.WeightedBond

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Connected nonempty block with a weight strictly less than its size. -/
abbrev Block :=
  {p : Finset V × Fin (Fintype.card V + 1) //
    p.2.val < p.1.card ∧ (G.induce (p.1 : Set V)).Connected}

namespace Block
variable {G} (a : Block G)
abbrev vertices : Finset V := a.val.1
abbrev weight : ℕ := a.val.2.val

theorem nonempty : a.vertices.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt a.property.1)

/-- The connected component containing the block, independent of its chosen point. -/
def component := G.connectedComponentMk a.nonempty.choose

theorem component_eq_of_mem {x : V} (hx : x ∈ a.vertices) :
    a.component = G.connectedComponentMk x := by
  apply SimpleGraph.ConnectedComponent.sound
  let f : (G.induce (a.vertices : Set V)) →g G := ⟨Subtype.val, fun h => h⟩
  exact (a.property.2.preconnected ⟨_, a.nonempty.choose_spec⟩ ⟨x, hx⟩).map f

theorem component_eq_of_subset {b : Block G} (hab : a.vertices ⊆ b.vertices) :
    a.component = b.component :=
  (a.component_eq_of_mem a.nonempty.choose_spec).trans
    (b.component_eq_of_mem (hab a.nonempty.choose_spec)).symm

end Block

/-- Having exactly one block through each vertex enforces both covering
and pairwise disjointness, including the prohibition on two weights on one block. -/
def IsPartition (P : Finset (Block G)) : Prop :=
  ∀ x : V, ∃! a : Block G, a ∈ P ∧ x ∈ a.vertices

abbrev Partition := {P : Finset (Block G) // IsPartition G P}

/-- Original weighted refinement in Section 2. Between w and w+l-1
is expressed with addition and strict upper bound to avoid truncated subtraction. -/
def Refines (P Q : Finset (Block G)) : Prop :=
  (∀ a ∈ P, ∃ b ∈ Q, a.vertices ⊆ b.vertices) ∧
  ∀ b ∈ Q,
    let t := P.filter fun a => a.vertices ⊆ b.vertices
    (∑ a ∈ t, a.weight) ≤ b.weight ∧ b.weight < (∑ a ∈ t, a.weight) + t.card

/-- Restrict a collection of weighted blocks to those of one connected component. -/
def slice (c : G.ConnectedComponent) (P : Finset (Block G)) : Finset (Block G) :=
  P.filter fun a => a.component = c

variable {G}

@[simp] theorem mem_slice {c : G.ConnectedComponent} {P : Finset (Block G)} {a : Block G} :
    a ∈ slice G c P ↔ a ∈ P ∧ a.component = c := Finset.mem_filter

theorem contained_slice (P : Finset (Block G)) (b : Block G) :
    (slice G b.component P).filter (fun a => a.vertices ⊆ b.vertices) =
      P.filter (fun a => a.vertices ⊆ b.vertices) := by
  ext a
  simp only [Finset.mem_filter, mem_slice]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, a.component_eq_of_subset h.2⟩, h.2⟩⟩

/-- Original weighted refinement holds precisely on every component separately. -/
theorem refines_iff_on_components (P Q : Finset (Block G)) :
    Refines G P Q ↔ ∀ c, Refines G (slice G c P) (slice G c Q) := by
  constructor
  · intro h c
    constructor
    · intro a ha
      obtain ⟨b, hb, hab⟩ := h.1 a (mem_slice.mp ha).1
      exact ⟨b, mem_slice.mpr ⟨hb, (a.component_eq_of_subset hab).symm.trans (mem_slice.mp ha).2⟩, hab⟩
    · intro b hb
      obtain ⟨hb', rfl⟩ := mem_slice.mp hb
      simpa only [contained_slice] using h.2 b hb'
  · intro h
    constructor
    · intro a ha
      obtain ⟨b, hb, hab⟩ := (h a.component).1 a (mem_slice.mpr ⟨ha, rfl⟩)
      exact ⟨b, (mem_slice.mp hb).1, hab⟩
    · intro b hb
      simpa only [contained_slice] using (h b.component).2 b (mem_slice.mpr ⟨hb, rfl⟩)

/-- A partition of one component, using ambient vertex labels. -/
def IsComponentPartition (c : G.ConnectedComponent) (P : Finset (Block G)) : Prop :=
  (∀ a ∈ P, a.component = c) ∧
  ∀ x : V, G.connectedComponentMk x = c → ∃! a : Block G, a ∈ P ∧ x ∈ a.vertices

abbrev ComponentPartition (c : G.ConnectedComponent) :=
  {P : Finset (Block G) // IsComponentPartition c P}

def restrictPartition (P : Partition G) (c : G.ConnectedComponent) : ComponentPartition c := by
  refine ⟨slice G c P.val, fun _ ha => (mem_slice.mp ha).2, ?_⟩
  intro x hx
  obtain ⟨a, ⟨ha,hxa⟩, hu⟩ := P.property x
  exact ⟨a, ⟨mem_slice.mpr ⟨ha, (a.component_eq_of_mem hxa).trans hx⟩, hxa⟩,
    fun b hb => hu b ⟨(mem_slice.mp hb.1).1, hb.2⟩⟩

private def joinBlocks (F : ∀ c : G.ConnectedComponent, ComponentPartition c) :
    Finset (Block G) := by
  letI := Fintype.ofFinite G.ConnectedComponent
  exact Finset.univ.biUnion (fun c => (F c).val)

private theorem mem_join_iff (F : ∀ c : G.ConnectedComponent, ComponentPartition c) (a : Block G) :
    a ∈ joinBlocks F ↔ a ∈ (F a.component).val := by
  simp only [joinBlocks, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, ha⟩
    exact (F c).property.1 a ha ▸ ha
  · intro ha
    exact ⟨_, ha⟩

def joinPartition (F : ∀ c : G.ConnectedComponent, ComponentPartition c) : Partition G := by
  refine ⟨joinBlocks F, ?_⟩
  intro x
  let c := G.connectedComponentMk x
  obtain ⟨a, ⟨ha, hxa⟩, huniq⟩ := (F c).property.2 x rfl
  refine ⟨a, ⟨(mem_join_iff F a).mpr ?_, hxa⟩, ?_⟩
  · exact (congrArg (fun j => a ∈ (F j).val) ((F c).property.1 a ha)).mpr ha
  · rintro b ⟨hb, hxb⟩
    exact huniq b ⟨(congrArg (fun j => b ∈ (F j).val) (b.component_eq_of_mem hxb)).mp
      ((mem_join_iff F b).mp hb), hxb⟩

/-- The block restriction underlying Proposition 2.1 is a genuine bijection. -/
def partitionEquivComponents : Partition G ≃ (∀ c : G.ConnectedComponent, ComponentPartition c) where
  toFun := restrictPartition
  invFun := joinPartition
  left_inv P := by
    apply Subtype.ext
    ext a
    exact (mem_join_iff _ a).trans (by simp [restrictPartition])
  right_inv F := by
    funext c
    apply Subtype.ext
    ext a
    change a ∈ slice G c (joinBlocks F) ↔ a ∈ (F c).val
    rw [mem_slice, mem_join_iff]
    constructor
    · rintro ⟨ha, rfl⟩
      exact ha
    · intro ha
      have h := (F c).property.1 a ha
      exact ⟨(congrArg (fun j => a ∈ (F j).val) h).mpr ha, h⟩

/-- Both directions of the order correspondence on actual weighted partitions. -/
theorem partitionEquiv_refines (P Q : Partition G) :
    Refines G P.val Q.val ↔ ∀ c,
      Refines G (partitionEquivComponents P c).val (partitionEquivComponents Q c).val :=
  refines_iff_on_components _ _

/-- The weight exponent used in the paper's Möbius polynomial adds under restriction. -/
theorem total_weight_eq_sum_slices [Fintype G.ConnectedComponent] (P : Finset (Block G)) :
    (∑ a ∈ P, a.weight) = ∑ c : G.ConnectedComponent, ∑ a ∈ slice G c P, a.weight := by
  simp only [slice, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem refines_refl (P : Partition G) : Refines G P.val P.val := by
  refine ⟨fun a ha => ⟨a, ha, fun _ hx => hx⟩, ?_⟩
  intro b hb
  have ht : P.val.filter (fun a => a.vertices ⊆ b.vertices) = {b} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hab⟩
      obtain ⟨x, hx⟩ := a.nonempty
      exact (P.property x).unique ⟨ha, hx⟩ ⟨hb, hab hx⟩
    · rintro rfl
      exact ⟨hb, fun _ hx => hx⟩
  simp [ht]

/-- Maximal elements in the graph's actual weighted-partition relation
are exactly tuples of maximal component partitions, even without a greatest element. -/
theorem maximal_iff_on_components (P : Partition G) :
    (∀ Q : Partition G, Refines G P.val Q.val → Refines G Q.val P.val) ↔
    ∀ c, ∀ T : ComponentPartition c,
      Refines G (restrictPartition P c).val T.val → Refines G T.val (restrictPartition P c).val := by
  classical
  let e := @partitionEquivComponents V _ G
  have hr := (partitionEquiv_refines P P).mp (refines_refl P)
  constructor
  · intro h c T hT
    let F := Function.update (e P) c T
    let Q := e.symm F
    have hQ (j) : e Q j = F j := congrFun (e.apply_symm_apply F) j
    have hPQ : Refines G P.val Q.val := by
      apply (partitionEquiv_refines P Q).mpr
      intro j
      change Refines G (e P j).val (e Q j).val
      rw [hQ]
      by_cases hj : j = c
      · subst j
        simpa [F, e, partitionEquivComponents] using hT
      · simpa [F, hj] using hr j
    have hc := (partitionEquiv_refines Q P).mp (h Q hPQ) c
    change Refines G (e Q c).val (e P c).val at hc
    rw [hQ] at hc
    simpa [F, e, partitionEquivComponents] using hc
  · intro h Q hPQ
    apply (partitionEquiv_refines Q P).mpr
    exact fun c => h c _ ((partitionEquiv_refines P Q).mp hPQ c)

#print axioms maximal_iff_on_components
#print axioms partitionEquivComponents
#print axioms partitionEquiv_refines
#print axioms total_weight_eq_sum_slices

end ClusterGraphAudit.WeightedBond
