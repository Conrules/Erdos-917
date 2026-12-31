import Erdos917.GradeTable
import Erdos917.GradeRun

/-!
# The vector space carried from one band to the next
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D W : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  {l t h : ℕ} {P : Finset Y} {R S A : Y → Finset X} {a : Y → X → D}
  {u : Y → X → W} {B : Submodule ℚ W} {c : X → W}
  {L : Y → D →ₗ[ℚ] W}
  {N : Y → Finset X} {C : ∀ y, Chain l (a y) (N y)}

/-- All row and target vectors revealed below a given level. -/
structure Revealed (C : ∀ y, Chain l (a y) (N y)) (P : Finset Y)
    (u : Y → X → W) (c : X → W) (B : Submodule ℚ W) (i : ℕ)
    (V : Submodule ℚ W) : Prop where
  incl : B ≤ V
  mem : ∀ y ∈ P, ∀ x ∈ entered C i y, c x ∈ V ∧ u y x ∈ V

variable {i : ℕ} {V : Submodule ℚ W}

omit [FiniteDimensional ℚ D] [FiniteDimensional ℚ W] in
theorem Revealed.independent (past : Revealed C P u c B i V)
    (free : ∀ E, (∀ y, E y ⊆ A y) → Free P E u) :
    volume P (entered C i) A ≤ finrank ℚ V := by
  apply free (fun y => A y ∩ entered C i y) (fun _ => inter_subset_left) V
  exact fun y hy x hx => (past.mem y hy x (mem_inter.mp hx).2).2

omit [FiniteDimensional ℚ D] [FiniteDimensional ℚ W] in
theorem Revealed.known (past : Revealed C P u c B i V) :
    ∀ x ∈ P.biUnion (entered C i), c x ∈ V := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := mem_biUnion.mp hx
  exact (past.mem y hy x hx).1

theorem Revealed.more (past : Revealed C P u c B i V)
    (d : Display P N A a u B c L) (hi : i < l)
    (freq : Often P (bands C i) (fun y => A y ∩ bands C i y) ∅ h) :
    ∃ Z : Submodule ℚ W, Revealed C P u c B (i+1) Z ∧
      h*l*finrank ℚ Z + h*(i+1)*(P.biUnion (entered C i)).card ≤
        h*l*finrank ℚ V + h*(i+1)*(P.biUnion (entered C (i+1))).card +
        h*(i+1)*volume P (bands C i) A +
        (l-(i+1))*volume P (bands C i) A := by
  let K := P.biUnion (entered C i)
  let U := fun y => A y ∩ bands C i y
  have rn (y : Y) : bands C i y ⊆ N y :=
    sdiff_subset.trans ((C y).step i).2.1
  have hist : ∀ y ∈ P, ∀ x ∈ entered C i y, L y (a y x) ∈ V := by
    intro y hy x hx
    have eq := past.incl (d.eq y hy x (((C y).best i).1 hx))
    obtain ⟨cc, uu⟩ := past.mem y hy x hx
    simpa only [sub_sub_cancel] using V.sub_mem (V.sub_mem uu cc) eq
  have cur : Display P (bands C i) U a u B c L := by
    constructor
    · intro y hy x hx na
      exact d.support y hy x (rn y hx) (fun ha => na (mem_inter.mpr ⟨ha,hx⟩))
    · exact fun y hy x hx => d.eq y hy x (rn y hx)
  have good : Often P (bands C i) U K h :=
    fun w hw x hx _ => freq w hw x hx (notMem_empty _)
  obtain ⟨Z, vz, mem, cost⟩ := cur.run (S := entered C i) (fun _ => inter_subset_right)
    (fun y => (C y).rate i) hi V past.incl K past.known hist good
  refine ⟨Z, ⟨past.incl.trans vz, ?_⟩, ?_⟩
  · intro y hy x hx
    rw [← table_split] at hx
    rcases mem_union.mp hx with old | new
    · exact ⟨vz (past.mem y hy x old).1, vz (past.mem y hy x old).2⟩
    · exact mem y hy x new
  · have b : ∑ y ∈ P, (U y \ K).card ≤ volume P (bands C i) A :=
      sum_le_sum fun _ _ => card_le_card sdiff_subset
    have kstep : K ∪ P.biUnion (bands C i) = P.biUnion (entered C (i+1)) :=
      table_union C i P
    rw [kstep] at cost
    exact cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _)


end Erdos917.ColumnElim
