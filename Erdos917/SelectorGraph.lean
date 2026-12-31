import Erdos917.SelectorTrim
import Erdos917.ChargeState

/-!
# Making one copy of every common row for each sampled index
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Draw Charge

variable {V I : Type*} [Fintype V] [LinearOrder I] {A N : V → Finset V}
  {R : V → V → Finset V} {f : I → V} {W : Finset V} {m : ℝ}

abbrev Spot (I : Type*) (W : Finset V) := I × ↥W

def row (p : Spot I W) : V := p.2.val

def pick (s : I → Prop) (i j : I) : I :=
  if s i then (if s j then min i j else i) else (if s j then j else min i j)

theorem pick_sym (s : I → Prop) (i j : I) : pick s i j = pick s j i := by
  by_cases a : s i <;> by_cases b : s j <;> simp [pick,a,b,min_comm]

theorem pick_end (s : I → Prop) (i j : I) : pick s i j = i ∨ pick s i j = j := by
  unfold pick
  rw [min_def]
  split_ifs <;> simp

theorem pick_true {s : I → Prop} {i j : I} (h : s i ∨ s j) : s (pick s i j) := by
  rcases pick_end s i j with eq|eq
  · rw [eq]
    by_contra a
    have b := h.resolve_left a
    simp [pick,a,b] at eq
    exact a (eq ▸ b)
  rw [eq]
  by_contra b
  have a := h.resolve_right b
  simp [pick,a,b] at eq
  exact b (eq ▸ a)

def flags (A : V → Finset V) (R : V → V → Finset V) (f : I → V)
    (p q : Spot I W) (i : I) : Prop := row q ∈ link A R (f i) (row p)

def graph (A : V → Finset V) (sym : ∀ x z, R x z = R z x)
    (f : I → V) (W : Finset V) : SimpleGraph (Spot I W) where
  Adj p q := p ≠ q ∧ (flags A R f p q p.1 ∨ flags A R f p q q.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm.imp (link_sym sym) (link_sym sym)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def copies (A : V → Finset V) (sym : ∀ x z, R x z = R z x)
    (f : I → V) (W : Finset V) : Network (Spot I W) I where
  graph := graph A sym f W
  tag := Prod.fst
  fee p q := pick (flags A R f p q) p.1 q.1
  sym p q := by
    have e : flags A R f p q = flags A R f q p :=
      funext fun _ => propext ⟨link_sym sym,link_sym sym⟩
    rw [e,pick_sym]
  ends p q _ := pick_end _ _ _

theorem flagged {sym : ∀ x z, R x z = R z x} {p q : Spot I W}
    (h : (copies A sym f W).graph.Adj p q) :
    row q ∈ link A R (f ((copies A sym f W).fee p q)) (row p) :=
  pick_true (s:=flags A R f p q) (i:=p.1) (j:=q.1) h.2

omit [LinearOrder I] in
theorem on_core [Fintype I] (p : Spot I (core A f)) (i : I) : f i ∈ A (row p) :=
  (mem_filter.mp p.2.property).2 i

end

end Erdos917.Selector
