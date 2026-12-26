import Erdos917.QuadraticPacket

/-!
# The quadratic inequalities for three shores

In order, the linear coordinates are N, a, b, d, u, Z, s₀, s₁,
then the three cover sizes, three cover-plus-rank parameters and
three inactive counts. The extra slots are C, three excesses and
the three missing-pair counts in cyclic order. Every inequality
used at a leaf is a consequence of the initial rows and the cuts
on its path.
-/

namespace Erdos917.Slots
noncomputable section

def sumCosts := X 1 + X 2 + X 3
def weight := sumCosts + X 4 - X 0
def single (i : ℕ) := if i = 0 then X 6 else if i = 1 then X 7 else
  weight - 2 • X 5 - X 6 - X 7
def overlapAt (i : ℕ) := single i + X 5
def costAt (i : ℕ) := X (1+i)
def sizeAt (i : ℕ) := costAt i - weight + overlapAt i
def coverAt (i : ℕ) := X (8+i)
def rankAt (i : ℕ) := X (11+i)
def inactive (i : ℕ) := X (14+i)
def excess (i : ℕ) := A (1+i)
def missing (i : ℕ) := A (4+i)

def edgeMargin (i : ℕ) := 5 • X 0 - 3 • sumCosts - overlapAt i - 3 • costAt i

def need (i : ℕ) : Quad :=
  missing i + missing ((i+2)%3) + X 4 * inactive i +
    (sizeAt i-inactive i) * (sizeAt i-inactive i-coverAt i) -
    sizeAt i * (costAt i-sizeAt i)

def balance : Quad :=
  A 0 - (X 1 * X 1 + X 2 * X 2 + (X 0 - X 1 - X 2) * X 3 +
    (X 3 - X 2) * overlapAt 2) - (excess 0 + excess 1 + excess 2)

def localLines (i : ℕ) : List Lin :=
  [single i,coverAt i,rankAt i-coverAt i,inactive i-rankAt i,
    sizeAt i-coverAt i-inactive i,coverAt i+rankAt i+costAt i-2 • sizeAt i]

def localBounds (i j : ℕ) : List Quad :=
  [excess i,
    missing i - rankAt i * rankAt j - coverAt i * (inactive j-rankAt j),
    missing i - rankAt i * rankAt j - coverAt j * (inactive i-rankAt i)]

def initial : Rows where
  lines := [X 0,X 1,X 2-X 1,X 3-X 2,X 4,X 5,X 0-X 1-X 2] ++
    localLines 0 ++ localLines 1 ++ localLines 2
  bounds := [balance,3 • balance-X 4 * (5 • X 0-3 • sumCosts-X 5-3 • X 3)] ++
    localBounds 0 1 ++ localBounds 1 2 ++ localBounds 2 0

def threshold (i p q : ℕ) : Lin :=
  (2*q) • edgeMargin i - p • (6 • costAt i + 3 • edgeMargin i)

def due (i p q : ℕ) : Quad := q • excess i - p • need i

def Payable (v : Values) : Prop := ∀ i < 3, ∀ p q : ℕ, 0 < p → 3*p < 2*q →
  0 ≤ (threshold i p q).eval v → 0 ≤ (due i p q).eval v

inductive Cut where
  | ratio (i p q : ℕ)
  | plane (coeff : List ℤ)

def Cut.test : Cut → Lin
  | .ratio i p q => threshold i p q
  | .plane coeff => vector coeff

def Cut.added : Cut → Quad
  | .ratio i p q => if i < 3 ∧ 0 < p ∧ 3*p < 2*q then due i p q else 0
  | .plane _ => 0

theorem Cut.sufficient {v : Values} (pay : Payable v) (c : Cut)
    (h : 0 ≤ c.test.eval v) : 0 ≤ c.added.eval v := by
  cases c with
  | plane _ => exact le_rfl
  | ratio i p q =>
    rw [Cut.added]
    split
    · next ok => exact pay i ok.1 p q ok.2.1 ok.2.2 h
    exact le_rfl

def Cut.yes (s : Rows) (c : Cut) : Rows := s.extend c.test c.added
def Cut.no (s : Rows) (c : Cut) : Rows := s.extend (-c.test) 0

def Proves (s : Rows) (target : ℕ) : Prop :=
  ∀ v : Values, v.Bounded → Payable v → s.Valid v →
    (target : ℝ) * (v.x 0 * v.x 0) ≤ 10000 * v.aux 0

theorem split_at {s : Rows} {target : ℕ} (c : Cut)
    (yes : Proves (c.yes s) target) (no : Proves (c.no s) target) : Proves s target := by
  intro v b hp h
  rcases le_total 0 (c.test.eval v) with l | r
  · exact yes v b hp (h.extend l (c.sufficient hp l))
  exact no v b hp (h.extend (neg_nonneg.mpr r) le_rfl)

theorem leaf {target : ℕ} {s : Rows} (p : Packet) (r : ℕ)
    (ok : p.ok s target (10^20) r = true) : Proves s target :=
  fun _ b _ h => Packet.bound ok (by decide) b h

end
end Erdos917.Slots
