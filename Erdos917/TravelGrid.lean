import Erdos917.TravelCover

/-!
# Changing the sign labels on a translated finite grid
-/

namespace Erdos917.TraceFit.Travel
open Finset SimpleGraph
open scoped Classical

open Cube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Type*} [Fintype D] {L t : ℕ} {h : ℝ}

variable {A M Ω : Type*} [AddCommGroup A] [AddCommGroup M]
    {π : E →+ A} {j : M →+ A} {g : ℕ → D → E}
    {p : ℕ → Ω → M} {σ : ℕ → Ω → D → ℚ} {r : ℝ}


def displacement (p : ℕ → Ω → M) (i : ℕ) (u : Ω) : M :=
  ∑ a ∈ range i, (p a u + p a u)

def track (p : ℕ → Ω → M) (t i : ℕ) (c : M × Ω) : M :=
  c.1 - displacement p t c.2 + displacement p i c.2

def index (p : ℕ → Ω → M) (t i : ℕ) (c : M × Ω) : M :=
  track p t i c + p i c.2

def Grid (g : ℕ → D → E) (π : E →+ A) (j : M →+ A)
    (p : ℕ → Ω → M) (σ : ℕ → Ω → D → ℚ) (t : ℕ) : Prop :=
  ∀ i < t, (∀ u, Signs (σ i u)) ∧ Function.Injective (σ i) ∧
    ∀ u, j (p i u) = π (signed (g i) (σ i u))

theorem Grid.frame (f : Grid g π j p σ t) :
    Frame (index p t) (fun i c => σ i c.2) g π (fun _ => j)
      (fun i c => j (track p t i c)) t := by
  constructor
  · intro i hi
    refine ⟨fun c => (f i hi).1 c.2,?_⟩
    rintro ⟨a,u⟩ ⟨b,v⟩ same eq
    have uv : u = v := (f i hi).2.1 eq
    subst v
    simp only [index,track,add_left_inj,sub_left_inj] at same
    rw [same]
  intro i hi c
  have e := (f i hi).2.2 c.2
  have eq : track p t (i+1) c = index p t i c + p i c.2 := by
    simp only [index,track,displacement,sum_range_succ,add_assoc]
  constructor
  · rw [← e,← map_add]
    rfl
  simp only [eq,map_add,e]

theorem track_zero (p : ℕ → Ω → M) (t : ℕ) (c : M × Ω) :
    track p t 0 c = c.1 - displacement p t c.2 := by
  simp [track,displacement]

theorem track_end (p : ℕ → Ω → M) (t : ℕ) (c : M × Ω) :
    track p t t c = c.1 := sub_add_cancel _ _

end Erdos917.TraceFit.Travel
