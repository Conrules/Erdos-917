import Erdos917.CubeBand
import Erdos917.FitCount

/-!
# A bridge estimate for witnesses containing reverse Hamming balls
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V} {P Q : V → V → Prop}
  {L : ℕ} {σ τ : V → D → ℚ}

/-- Every witness qualified for a center contains its whole label class
and all labels agreeing with the center in at most L positions. -/
def Centers (G : SimpleGraph V) (X : Finset V) (P : V → V → Prop)
    (σ : V → D → ℚ) (L : ℕ) : Prop :=
  (∀ x ∈ X, Signs (σ x)) ∧
  ∀ p x, x ∈ X → G.Adj p x → P p x → ∀ z ∈ X,
    σ x = σ z ∨ (univ.filter fun i => σ x i = σ z i).card ≤ L → G.Adj p z

theorem labels {A : Finset ℕ} (h : Centers G X P σ L) (le : A.card ≤ L) :
    Labels G X P (fun z : V × Fin 1 => σ z.1) A.card := by
  intro p x hx px ok i
  refine ⟨h.1 x hx,?_⟩
  intro z hz j bad
  have miss : ¬ (σ x = σ z ∨ (univ.filter fun a => σ x a = σ z a).card ≤ L) :=
    fun e => bad ⟨h.2 p x hx px ok z hz e,fun _ => Subsingleton.elim _ _⟩
  obtain ⟨ne,gt⟩ := not_or.mp miss
  constructor
  · obtain ⟨a,ha⟩ := Function.ne_iff.mp ne
    refine card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change σ x a * σ z a = -1
    rcases h.1 x hx a with e|e <;> rcases h.1 z hz a with f|f
    all_goals first | exact (ha (e.trans f.symm)).elim | norm_num [e,f]
  · refine (le.trans_lt (lt_of_not_ge gt)).trans_le (card_le_card ?_)
    intro a ha
    have eq := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change -σ x a * σ z a = -1
    rw [eq]
    rcases h.1 z hz a with e|e <;> norm_num [e]

theorem centers_fit (h : Centers G X P σ L) (hd : L < Fintype.card D) :
    Fits G X P (tail D (band (Fintype.card D) L)).card := by
  have le := band_size (Fintype.card D) L
  exact fit _ (by decide) (le.trans_lt hd) (by simp) (labels h le)

theorem centers_count [Fintype V] (h : Centers G X P σ L) (g : Centers G Y Q τ L)
    (hd : L < Fintype.card D) :
    (pairs G X Y P Q).card * L^2 ≤
      2 * (Fintype.card D * 2^Fintype.card D) * Fintype.card V := by
  have b := pairs_bound (centers_fit h hd) (centers_fit g hd)
  have d := dimension D L
  calc
    _ ≤ _ := Nat.mul_le_mul_right (L^2) b
    _ = 2 * ((tail D (band (Fintype.card D) L)).card * L^2) * Fintype.card V := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ d)


end Erdos917.TraceFit.Cube
