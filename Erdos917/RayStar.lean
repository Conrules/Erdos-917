import Erdos917.CenterLists
import Erdos917.MarkedCost

/-!
# Deletion colorings with only one required center
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}

/-- The three spokes are edges of F. The other three edges of the
four-clique are required only in G. -/
structure Star (G F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4) : Prop where
  crit : EdgeCritical G 5
  narrow : Narrow G F
  sub : F ≤ G
  clique : ∀ i j, i ≠ j → G.Adj (v i) (v j)
  retained : Center F v k

theorem Star.frame (s : Star G F v k) : FourFrame G G v :=
  frame_of_two (i := 0) (j := 1) s.clique (s.clique 0) (s.clique 1) (by decide)

theorem Star.not_two (s : Star G F v k) : ¬TwoOn G (F.neighborSet (v k)) := by
  intro low
  have big : 2 < (univ.erase k).card := by simp
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp big
  exact low.link_independent (s.retained a (mem_erase.mp ha).1.symm)
    _ (s.retained b (mem_erase.mp hb).1.symm) (s.clique a b ab)
    _ (s.retained c (mem_erase.mp hc).1.symm) (s.clique a c ac) (s.clique b c bc)

/-- Colors normalized on the four anchors, with one possible conflict. -/
structure Paint (G : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4)
    (x : V) (f : V → Fin 5) : Prop where
  proper : ProperOff G (v k) x f
  norm : ∀ i, f (v i) = i.castSucc

theorem Star.paint (s : Star G F v k) (edge : F.Adj (v k) x)
    (out : x ∉ Set.range v) : ∃ f, Paint G v k x f := by
  obtain ⟨h,hf⟩ := colorable_delete_iff.mp (s.crit.erase (s.sub edge))
  obtain ⟨g,hg,e⟩ := normalize_four s.frame out hf
  exact ⟨g,hg,e⟩

theorem Star.palette (s : Star G F v k) (edge : F.Adj (v k) x)
    (out : x ∉ Set.range v) (h : Paint G v k x f)
    (hy : F.Adj (v k) y) (ne : y ≠ x) :
    ∃ i : Fin 4, i ≠ k ∧ f y = i.castSucc := by
  have miss := (s.narrow (v k)).resolve_left s.not_two x edge f h.proper
  unfold Full at miss
  push Not at miss
  obtain ⟨d,dk,avoid⟩ := miss
  have other (j : Fin 4) : j.castSucc ≠ d := by
    rw [← h.norm]
    by_cases e : k = j
    · rw [← e]
      exact Ne.symm dk
    · exact avoid _ (s.retained j e) (fun e' => out ⟨j,e'⟩)
  have nd := avoid _ hy ne
  have cases (c : Fin 5) : c = Fin.last 4 ∨ ∃ i : Fin 4, c = i.castSucc := by
    revert c
    decide
  obtain d4 | ⟨j,hj⟩ := cases d
  · obtain e | ⟨i,hi⟩ := cases (f y)
    · exact (nd (e.trans d4.symm)).elim
    · refine ⟨i,?_,hi⟩
      rintro rfl
      exact h.proper.validAt ⟨hy.ne',ne⟩ (s.sub hy.symm) (hi.trans (h.norm _).symm)
  · exact (other j hj.symm).elim

/-- The labels use adjacency in G even at missing edges of F. -/
noncomputable def available (G : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4) (z : V) :=
  (labels G v z).erase k

theorem Paint.free (h : Paint G v k x f) (out : x ∉ Set.range v)
    (ne : i ≠ k) (eq : f z = i.castSucc) :
    i ∈ available G v k z := by
  refine mem_erase.mpr ⟨ne,mem_labels.mpr ?_⟩
  intro e
  have neq : v i ≠ v k := by
    intro same
    have t := congrArg f same
    rw [h.norm,h.norm] at t
    exact ne (by simpa using t)
  exact h.proper.validAt ⟨neq,fun h => out ⟨i,h⟩⟩ e ((h.norm _).trans eq.symm)

end Erdos917.Ray
