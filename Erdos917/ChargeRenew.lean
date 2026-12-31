import Erdos917.ChargeMark

/-!
# New weights after adding the isolated marks
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}
    {p : V → ℝ} {r : V → Prop} {f : V → Bool}

open Draw

def Network.safe (F : Network V I) (X : Finset V) (p : V → ℝ) (r : V → Prop) (y : V) : Prop :=
  r y ∧ F.expose X p y ≤ 1/2

def Network.renew (F : Network V I) (X : Finset V) (p : V → ℝ) (r : V → Prop)
    (w : V → ℝ) (f : V → Bool) (y : V) : ℝ :=
  if y ∈ X then w y * skip (insert y (F.near X y)) f
  else if F.safe X p r y then w y / stay p (F.near X y) * skip (F.near X y) f else 0

omit [Fintype V] in
theorem safe_stay (hp : Legal p) (h : F.safe X p r y) :
    1/2 ≤ stay p (F.near X y) := by
  have a := h.2
  unfold Network.expose at a
  linarith only [a,hp.loss (F.near X y)]

omit [Fintype V] in
theorem renew_range (hp : Legal p) (lo : 0 ≤ w y) (F : Network V I)
    (X : Finset V) (r : V → Prop) (f : V → Bool) :
    0 ≤ F.renew X p r w f y ∧ F.renew X p r w f y ≤ 2*w y := by
  unfold Network.renew
  split
  · unfold skip; split <;> constructor <;> linarith
  split
  next e =>
    have h := safe_stay hp e
    have pos : 0 < stay p (F.near X y) := by linarith
    have b : w y / stay p (F.near X y) ≤ 2*w y :=
      (div_le_iff₀ pos).mpr (by nlinarith)
    unfold skip
    split <;> simp only [mul_one,mul_zero] <;> constructor <;> first | positivity | linarith
  exact ⟨le_rfl,by positivity⟩

omit [Fintype V] in
theorem renew_here (hx : x ∈ X) (lo : 0 ≤ w x) (F : Network V I)
    (p : V → ℝ) (r : V → Prop) (f : V → Bool) :
    F.renew X p r w f x ≤ w x := by
  rw [Network.renew,if_pos hx]
  unfold skip
  split <;> simp [lo]

omit [Fintype V] in
theorem renew_room (h : 0 < F.renew X p r w f x) : F.room (F.winners X f) x := by
  intro y hy
  obtain ⟨my,hit,_⟩ := mem_filter.mp hy
  have hit_ne (S : Finset V) (e : y ∈ S) : skip S f = 0 :=
    if_neg (fun no => Bool.false_ne_true ((no y e).symm.trans hit))
  unfold Network.renew at h
  split at h
  · have out : y ∉ insert x (F.near X x) := by
      intro e
      rw [hit_ne _ e,mul_zero] at h
      exact lt_irrefl _ h
    exact ⟨fun e => out (mem_insert.mpr (Or.inl e.symm)),
      fun xy => out (mem_insert.mpr (Or.inr (near_mem.mpr ⟨my,xy⟩)))⟩
  next miss =>
    split at h
    · refine ⟨fun e => miss (e.symm ▸ my),?_⟩
      intro xy
      rw [hit_ne _ (near_mem.mpr ⟨my,xy⟩),mul_zero] at h
      exact lt_irrefl _ h
    exact False.elim (lt_irrefl _ h)

theorem Trial.update (h : Trial w g) (s : State F U w) (low : Bounded d w)
    (lo : 0 < τ) (hi : τ ≤ 1/256) (pos : 0 < law (pulse τ g) f)
    (X : Finset V) (r : V → Prop) :
    State F (U ∪ F.winners X f) (F.renew X (pulse τ g) r w f) := by
  have b (v : V) := renew_range (h.legal lo hi) (s.non v) F X r f
  refine ⟨h.extend s pos X,fun v => (b v).1,fun v =>
    (b v).2.trans (by linarith only [low.half v]),?_⟩
  intro x hx y hy
  rcases mem_union.mp hy with u|win
  · exact s.room x (by linarith only [hx,(b x).2]) y u
  exact renew_room hx y win

theorem renew_mean (hp : Legal p) (lo : 0 ≤ w y) (F : Network V I)
    (X : Finset V) (r : V → Prop) :
    avg p (fun f => F.renew X p r w f y) ≤ w y := by
  by_cases h : y ∈ X
  · exact (hp.mono (fun f => renew_here h lo F p r f)).trans (avg_const p _).le
  simp only [Network.renew,if_neg h]
  by_cases e : F.safe X p r y
  · have ap : 0 < stay p (F.near X y) := by linarith only [safe_stay hp e]
    simp only [if_pos e]
    rw [avg_smul,no_mark,div_mul_cancel₀ _ ap.ne']
  simp only [if_neg e,avg_const,lo]

end

end Erdos917.Charge
