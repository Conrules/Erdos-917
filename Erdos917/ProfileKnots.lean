import Erdos917.ProfileRay

/-!
# Integer checks at the nodes of a sum of truncated tests
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

/-- The coefficients of a truncated linear function and its weights
in the tests with one center and with external witnesses. -/
structure Ray where
  A : ℕ
  B : ℕ
  center : ℕ
  extra : ℕ

noncomputable def Ray.value (f : Ray) (d k : ℕ) (x : ℝ) : ℝ :=
  (f.center:ℝ)*(1+x)*max ((f.A:ℝ)-f.B*x) 0 +
  if (d:ℝ) < k*x then (f.extra:ℝ)*max ((f.A:ℝ)-f.B*x) 0 else 0

def Ray.eval (f : Ray) (d k a b : ℕ) : ℕ :=
  let z := f.A*b-f.B*a
  f.center*(b+a)*z + if d*b < k*a then f.extra*b*z else 0

noncomputable def total (d k : ℕ) : List Ray → ℝ → ℝ
  | [], _ => 0
  | f::L, x => f.value d k x + total d k L x

def whole (d k a b : ℕ) : List Ray → ℕ
  | [] => 0
  | f::L => f.eval d k a b + whole d k a b L

def knots (d k : ℕ) (L : List Ray) : List (ℕ × ℕ) :=
  (0,1)::(d,k)::L.map (fun f => (f.A, f.B))

def accept (g D d k : ℕ) (L : List Ray) (p : ℕ × ℕ) : Bool :=
  decide (D*p.2^2 ≤ g*p.1*p.2 + whole d k p.1 p.2 L)

def verify (g D d k : ℕ) (L : List Ray) : Bool :=
  (knots d k L).all (accept g D d k L)

variable {d k g D a b : ℕ} {L : List Ray} {l x r : ℝ}

theorem total_nonneg (L : List Ray) (d k : ℕ) (hx : 0 ≤ x) : 0 ≤ total d k L x := by
  induction L with
  | nil => exact le_rfl
  | cons f L ih =>
    refine add_nonneg ?_ ih
    unfold Ray.value
    have z := le_max_right ((f.A:ℝ)-f.B*x) 0
    split <;> positivity

theorem total_chord (L : List Ray) (ll : l ≤ x) (rr : x ≤ r)
    (br : ∀ f ∈ L, (f.A:ℝ)/f.B ≤ l ∨ r ≤ (f.A:ℝ)/f.B)
    (gate : (d:ℝ)/k ≤ l ∨ r ≤ (d:ℝ)/k) : Chord l x r (total d k L) := by
  induction L with
  | nil => exact chord_zero _ _ _
  | cons f L ih =>
    have h := br f (List.mem_cons_self ..)
    have p : Chord l x r (f.value d k) :=
      chord_sum (chord_center (c := f.center) (by positivity) (by positivity) ll rr h)
        (chord_gate (e := f.extra) (by positivity) (by positivity)
          (by positivity) (by positivity) ll rr h gate)
    have q := ih fun a ha => br a (List.mem_cons_of_mem _ ha)
    exact chord_sum p q

end Erdos917.Profile
