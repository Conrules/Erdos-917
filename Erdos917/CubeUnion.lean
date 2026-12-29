import Erdos917.CubeBall

/-!
# All incidences of a reverse ball, including points off the center
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V} {P Q : V → V → Prop}
    {L R : ℕ} {σ τ : V → D → ℚ}

def region (u v : D → ℚ) (R : ℕ) : Prop :=
  u = v ∨ dist (fun i => -u i) v ≤ R

theorem region_row {A : Finset ℕ} {u v : D → ℚ} (hu : Signs u) (hv : Signs v)
    (hd : A.card < Fintype.card D) (hl : 2*A.card ≤ R) (hx : region u v R) :
    ∃ a : Finset D → ℚ, (∑ s ∈ tail D A, a s * char v s) ≠ 0 ∧
      ∀ z : D → ℚ, Signs z → (∑ s ∈ tail D A, a s * char z s) ≠ 0 → region u z R := by
  rcases hx with rfl|h
  · obtain ⟨a,p,q⟩ := center_row hu hd
    refine ⟨a,p,fun z hz nz => (q z hz nz).imp_right fun t => t.trans ?_⟩
    omega
  have opp : Signs (fun i => -u i) := by
    intro i
    rcases hu i with e|e <;> norm_num [e]
  obtain ⟨a,p,q⟩ := supported opp hv hd.le hl h
  exact ⟨a,p,fun z hz nz => .inr (q z hz nz)⟩

/-- The qualifying center may depend on the incidence. -/
def Regions (G : SimpleGraph V) (X : Finset V) (P : V → V → Prop)
    (σ : V → D → ℚ) (R : ℕ) : Prop :=
  (∀ x ∈ X, Signs (σ x)) ∧
  ∀ p x, x ∈ X → G.Adj p x → P p x →
    ∃ u, Signs u ∧ region u (σ x) R ∧
      ∀ z ∈ X, region u (σ z) R → G.Adj p z

theorem regions_fit (h : Regions G X P σ R)
    (hd : L < Fintype.card D) (lim : 2*L ≤ R) :
    Fits G X P (tail D (band (Fintype.card D) L)).card := by
  let A := band (Fintype.card D) L
  have le : A.card ≤ L := band_size _ _
  refine fit_of_rows (tail D A) (fun s z => char (σ z.1) s)
    (b:=1) (by decide) (by simp [A]) ?_
  intro p x hx px ok i
  obtain ⟨u,hu,hx',all⟩ := h.2 p x hx px ok
  obtain ⟨a,ne,supp⟩ := region_row hu (h.1 x hx) (le.trans_lt hd) (by omega) hx'
  exact ⟨a,ne,fun z hz j nz =>
    ⟨all z hz (supp _ (h.1 z hz) nz),fun _ => Subsingleton.elim _ _⟩⟩

theorem regions_count [Fintype V] (h : Regions G X P σ R) (g : Regions G Y Q τ R)
    (hd : L < Fintype.card D) (lim : 2*L ≤ R) :
    (pairs G X Y P Q).card * L^2 ≤
      2 * (Fintype.card D * 2^Fintype.card D) * Fintype.card V := by
  have b := pairs_bound (regions_fit h hd lim) (regions_fit g hd lim)
  calc
    _ ≤ _ := Nat.mul_le_mul_right (L^2) b
    _ = 2 * ((tail D (band (Fintype.card D) L)).card * L^2) * Fintype.card V := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (dimension D L))


end Erdos917.TraceFit.Cube
