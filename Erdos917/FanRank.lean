import Erdos917.FanGeometry

/-!
# Simultaneous price and rank tests for the two ends of an edge
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A B C D Q P W R I J : Finset V} {i j k : ℕ} {Z H T L M s t α β r w d u : ℝ}

/-- Both exclusive neighborhoods are charged against one rectangle.
The same missing degree appears with opposite signs in the two factors. -/
theorem AnchorTriple.fan_rank (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (miss : ∀ x ∈ B, x ≠ b ∧ ¬F.Adj b x) (data : ShoreData G F b B j i k) :
    let A := shore F a b c
    let C := shore F c b a
    let z := (lackIn F B a:ℝ)+lackIn F B c
    let L := 4*(Fintype.card V+2:ℝ)-4*cost F 4 b-3*(cost F 4 a+cost F 4 c)-
      4*(common3 F a b c).card+2*z
    let Z := max 0 (2*(B.card:ℝ)-cost F 4 b-j-2*z)
    let Q := (holes F (outNbr F b) B:ℝ)
    L*Z ≤ 2*Q ∧ ∃ I J, MaxStable G A I ∧ MaxStable G C J ∧
      (L-(A \ I).card-(C \ J).card)*Z ≤ Q := by
  intro A C z L Z Q
  obtain ⟨Y,sub,l,r,sz⟩ := fan_columns miss a c
  have h := (shore_anchors t.ab t.ac t.bc).subsets le_rfl (Subset.refl A) l
  have h' := (shore_anchors t.bc.symm t.ac.symm t.ab.symm).subsets le_rfl (Subset.refl C) r
  obtain ⟨I,v⟩ := maxStable_exists G A
  obtain ⟨J,w⟩ := maxStable_exists G C
  have nz : 0 ≤ Z := le_max_left _ _
  have keep : Z ≤ max 0 (2*(Y.card:ℝ)-cost F 4 b-j) := by
    unfold Z z
    exact max_le_max le_rfl (by linarith only [sz])
  have m (x) (hx : x ∈ Y) := (miss x (sub hx)).2
  obtain ⟨b₁,b₂⟩ := rank_two_bounds h crit scr.le scr.narrow
    (fun _ hx => ((mem_shore F).mp hx).2.1) m v sub data nz keep
  obtain ⟨c₁,c₂⟩ := rank_two_bounds h' crit scr.le scr.narrow
    (fun _ hx => ((mem_shore F).mp hx).2.1) m w sub data nz keep
  have sum : (holes F A Y:ℝ)+holes F C Y ≤ Q :=
    fan_holes (Subset.refl A) (Subset.refl C) sub
  have side : L ≤ (2*(A.card:ℝ)-cost F 4 a)+(2*(C.card:ℝ)-cost F 4 c) :=
    fan_sides t (fun x hx => (miss x hx).2)
  have both := mul_le_mul_of_nonneg_right side nz
  exact ⟨by linarith only [b₂,c₂,sum,both],I,J,v,w,by linarith only [b₁,c₁,sum,both]⟩

end Erdos917
