import Erdos917.TravelCharge

/-!
# Lifting a sequence of moves through an additive quotient
-/

namespace Erdos917.TraceFit.Travel
open Finset SimpleGraph
open scoped Classical

open Cube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Type*} [Fintype D] {L t : ℕ} {h : ℝ}

variable {C I A : Type*} [AddCommGroup A]
  {block : ℕ → C → I} {σ : ℕ → C → D → ℚ}
  {g : ℕ → D → E} {π : E →+ A} {base : ℕ → I → A} {pos : ℕ → C → A}
  {c b : C} {r : ℝ}


/-- The image of the block center is the midpoint of the two positions
of each occurrence. The center need not identify the block uniquely. -/
def Frame (block : ℕ → C → I) (σ : ℕ → C → D → ℚ) (g : ℕ → D → E)
    (π : E →+ A) (base : ℕ → I → A) (pos : ℕ → C → A) (t : ℕ) : Prop :=
  Valid block σ t ∧ ∀ i < t, ∀ b,
    base i (block i b) = pos i b + π (signed (g i) (σ i b)) ∧
    pos (i+1) b = base i (block i b) + π (signed (g i) (σ i b))

theorem Frame.lift (f : Frame block σ g π base pos t) (hp : 0 ≤ h)
    {n : ℕ} (le : n ≤ t) (w : Walk (jump block σ L) c n b) :
    ∃ u : E, pos n b = pos 0 c + π u ∧
      ∀ φ : StrongDual ℝ E, φ u ≤ ∑ i ∈ range n, cost (g i) φ L h := by
  induction n generalizing b with
  | zero =>
    have e : c = b := w
    exact ⟨0,by simp [e],by simp⟩
  | succ n ih =>
    obtain ⟨a,path,eq,near⟩ := w
    have lt : n < t := le
    obtain ⟨u,p,d⟩ := ih lt.le path
    let v := signed (g n) (σ n a) + signed (g n) (σ n b)
    refine ⟨u+v,?_,fun φ => ?_⟩
    · rw [(f.2 n lt b).2,← eq,(f.2 n lt a).1,p]
      simp only [v,map_add,add_assoc]
    rw [map_add,sum_range_succ]
    exact add_le_add (d φ)
      (linear_step _ _ hp ((f.1 n lt).1 a) ((f.1 n lt).1 b) near)

theorem Frame.last (f : Frame block σ g π base pos t) (a : Bound g t L h r)
    (w : Walk (jump block σ L) c t b) :
    ∃ u : E, pos t b = pos 0 c + π u ∧ ‖u‖ ≤ r := by
  obtain ⟨u,eq,est⟩ := f.lift a.1 le_rfl w
  exact ⟨u,eq,a.norm est⟩

end Erdos917.TraceFit.Travel
