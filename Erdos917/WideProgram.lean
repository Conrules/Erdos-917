import Erdos917.WidePacket
import Erdos917.ContactProgram

/-!
# A family of quadratic programs with both loss totals

All slope lists are parameters. For a triple (a,b,h), the first
price in the rectangle inequality is a / b and the second is h.
An entry with denominator zero contributes a zero row.
-/

namespace Erdos917.Slots.Expanded
noncomputable section

structure Prices where
  degree : List ℕ
  rectangle : List (ℕ × ℕ × ℕ)

def arcs (i : ℕ) := aux16 (7+i)
def lost (i : ℕ) := aux16 (10+i)
def service (i : ℕ) := aux16 (13+i)
def gap (i : ℕ) := costAt i - sizeAt i
def outer (i : ℕ) := coverAt i + gap i

def basic (i : ℕ) : List Wide :=
  [arcs i, lost i, service i, widen (X 4 * radius i) - lost i,
   widen (X 4 * (gap i + coverAt i)) - service i,
   widen (excess i + coverAt i * costAt i) - arcs i,
   widen (excess i) + arcs i - widen (need i) - lost i]

def observer (i r : ℕ) : Wide :=
  (2*r) • (widen (coverAt i * outer i) - arcs i) +
    (r*r) • widen (coverAt i * coverAt i) + widen (outer i * outer i) +
    4 • widen (excess i)

def matching (i j r : ℕ) : Wide :=
  (2*r) • (widen (coverAt i * (outer i + coverAt i)) - arcs i) +
    (r*r) • widen (coverAt i * coverAt i) + widen (gap i * gap i) +
    4 • widen (excess i - coverAt i * markedGap i j)

def rectLine (i a b h : ℕ) : Lin :=
  a • radius i + (b*h) • gap i - (a*h) • X 4

def rectangle (i a b h : ℕ) : Wide :=
  if b = 0 then 0 else
  (4*a*h) •
    (b • (widen (excess i) + arcs i - widen (need i) +
      widen (radius i * (radius i - coverAt i)) - widen (radius i * gap i)) +
      a • lost i - b • lost i + (b*h) • service i) +
    widen (rectLine i a b h * rectLine i a b h)

def sideRows (p : Prices) (i j : ℕ) : List Wide :=
  basic i ++ p.degree.flatMap (fun r => [observer i r,matching i j r]) ++
    p.rectangle.map (fun t => rectangle i t.1 t.2.1 t.2.2)

def totals : List Wide :=
  [widen (balance-X 4 * (2 • X 4+(inactive 0+inactive 1+inactive 2)-X 3)) -
     (lost 0 + lost 1 + lost 2),
   widen (balance-X 4 * (X 0-2 • weight-(coverAt 0+coverAt 1+coverAt 2)+X 4-X 3)) -
     (service 0 + service 1 + service 2)]

def program (p : Prices) : Rows where
  lines := contactRows.lines
  bounds := contactRows.bounds.map widen ++ totals ++
    sideRows p 0 1 ++ sideRows p 1 0 ++ sideRows p 2 0

end
end Erdos917.Slots.Expanded
