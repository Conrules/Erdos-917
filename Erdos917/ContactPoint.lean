import Erdos917.ContactService

/-!
# Accounting for the union of the neighborhoods of a triple

Charge each exterior vertex according to how many anchors it misses.
A single-anchor neighbor can contribute to at most two of the four
counts on the left. The contact condition in this step is in G.
-/

namespace Erdos917.ContactCount
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c p : V}

noncomputable def hit (A : Finset V) (p : V) : ℕ := if p ∈ A then 1 else 0

theorem hit_sum (A : Finset V) : (∑ p, hit A p) = A.card := by
  simp [hit]

omit [Fintype V] in
theorem hit_le (A : Finset V) (p : V) : hit A p ≤ 1 := by
  unfold hit
  split <;> omega

omit [Fintype V] in
theorem hit_zero {A : Finset V} (ha : p ∉ A) : hit A p = 0 := if_neg ha

omit [Fintype V] in
theorem hit_one {A : Finset V} (ha : p ∈ A) : hit A p = 1 := if_pos ha

theorem one_anchor (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (ap : F.Adj a p) (cp : ¬F.Adj c p) :
    hit (contact G (common3 F a b c) \ common3 F a b c) p +
      hit (service G F b c a) p + hit (service G F c a b) p ≤ 2 := by
  have no : ¬(p ∈ contact G (common3 F a b c) \ common3 F a b c ∧
      p ∈ service G F b c a ∧ p ∈ service G F c a b) := by
    rintro ⟨z,u,w⟩
    exact t.no_double crit pair le ap (fun e => cp (e.symm ▸ t.bc.symm))
      (mem_sdiff.mp z).1 (mem_inter.mp u).2 (mem_inter.mp w).2
  unfold hit
  split_ifs <;> first | omega | exact (no ⟨by assumption,by assumption,by assumption⟩).elim

theorem service_zero (G : SimpleGraph V) (h : F.Adj a p) (b c : V) :
    hit (service G F a b c) p = 0 :=
  hit_zero fun m => ((mem_absent F).mp (mem_sdiff.mp (mem_inter.mp m).1).1) h

theorem shore_point (G : SimpleGraph V) (bp : F.Adj b p) (cp : F.Adj c p)
    (ap : ¬F.Adj a p) :
    hit (contact G (common3 F a b c) \ common3 F a b c) p + hit (service G F a b c) p ≤
      hit (reached G F a b c) p + 2 * hit {a} p := by
  by_cases eq : p = a
  · rw [hit_one (mem_singleton.mpr eq)]
    exact (Nat.add_le_add (hit_le _ _) (hit_le _ _)).trans (by omega)
  have mem := (mem_shore F).mpr ⟨eq,ap,bp,cp⟩
  rw [hit_zero (A := service G F a b c) (fun m => (mem_sdiff.mp (mem_inter.mp m).1).2 mem)]
  by_cases m : p ∈ contact G (common3 F a b c) \ common3 F a b c
  · rw [hit_one m,hit_one (A := reached G F a b c) (mem_inter.mpr ⟨mem,(mem_sdiff.mp m).1⟩)]
    omega
  rw [hit_zero m]
  omega

set_option maxHeartbeats 600000 in
theorem point (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (p : V) :
    hit (contact G (common3 F a b c) \ common3 F a b c) p +
      hit (service G F a b c) p + hit (service G F b c a) p + hit (service G F c a b) p + 2 ≤
    hit (reached G F a b c) p + hit (reached G F b c a) p + hit (reached G F c a b) p +
      2 * (hit (absent F a) p + hit (absent F b) p + hit (absent F c) p +
       hit (common3 F a b c) p + hit {a} p + hit {b} p + hit {c} p) := by
  have miss {z} (e : ¬F.Adj z p) : hit (absent F z) p = 1 := hit_one ((mem_absent F).mpr e)
  by_cases ap : F.Adj a p
  · have e := service_zero G ap b c
    by_cases bp : F.Adj b p
    · have f := service_zero G bp c a
      by_cases cp : F.Adj c p
      · have g := service_zero G cp a b
        have u : p ∈ common3 F a b c := mem_common3.mpr ⟨ap,bp,cp⟩
        have z : hit (contact G (common3 F a b c) \ common3 F a b c) p = 0 :=
          hit_zero fun m => (mem_sdiff.mp m).2 u
        have n := hit_one u
        omega
      have h := shore_point G ap bp cp
      rw [common3_rotate F b c a,common3_rotate F a b c] at h
      have v := miss cp
      omega
    have u := miss bp
    by_cases cp : F.Adj c p
    · have f := service_zero G cp a b
      have h := shore_point G cp ap bp
      rw [common3_rotate F a b c] at h
      omega
    have j := miss cp
    have s := one_anchor t crit pair le ap cp
    omega
  have u := miss ap
  by_cases bp : F.Adj b p
  · have f := service_zero G bp c a
    by_cases cp : F.Adj c p
    · have g := service_zero G cp a b
      have h := shore_point G bp cp ap
      omega
    have j := miss cp
    have s := one_anchor t.rotate crit pair le bp ap
    rw [common3_rotate F a b c] at s
    omega
  have j := miss bp
  by_cases cp : F.Adj c p
  · have g := service_zero G cp a b
    have s := one_anchor t.rotate.rotate crit pair le cp bp
    rw [common3_rotate F b c a,common3_rotate F a b c] at s
    omega
  have l := miss cp
  have h := hit_le (contact G (common3 F a b c) \ common3 F a b c) p
  have i := hit_le (service G F a b c) p
  have k := hit_le (service G F b c a) p
  have r := hit_le (service G F c a b) p
  omega


theorem sum_services (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) :
    (contact G (common3 F a b c)).card +
      (service G F a b c).card + (service G F b c a).card + (service G F c a b).card +
      2 * Fintype.card V ≤
    (reached G F a b c).card + (reached G F b c a).card + (reached G F c a b).card +
      2 * (lack F a + lack F b + lack F c + (common3 F a b c).card) + 8 := by
  have total := sum_le_sum (s := univ) fun p _ => point t crit pair le p
  simp only [sum_add_distrib,← mul_sum,hit_sum,card_singleton,
    sum_const,smul_eq_mul,card_univ] at total
  have small := t.little_inter crit pair.narrow le
  unfold lack
  unfold absent at total
  omega

theorem inactive_point (F G : SimpleGraph V) (a b c p : V) :
    hit (contact G (common3 F a b c) \ common3 F a b c) p +
      hit (shore F a b c) p + hit (shore F b c a) p + hit (shore F c a b) p +
      hit (common3 F a b c) p ≤
    1 + hit (reached G F a b c) p + hit (reached G F b c a) p + hit (reached G F c a b) p := by
  unfold reached
  rw [common3_rotate F b c a,common3_rotate F a b c]
  by_cases ap : F.Adj a p <;> by_cases bp : F.Adj b p <;> by_cases cp : F.Adj c p <;>
    simp only [hit,mem_sdiff,mem_inter,mem_common3,mem_shore,ap,bp,cp] <;>
      simp <;> split_ifs <;> simp_all

theorem sum_inactive (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) :
    (contact G (common3 F a b c)).card +
      (shore F a b c).card + (shore F b c a).card + (shore F c a b).card +
      (common3 F a b c).card ≤
    Fintype.card V + (reached G F a b c).card + (reached G F b c a).card +
      (reached G F c a b).card + 2 := by
  have total := sum_le_sum (s := univ) fun p _ => inactive_point F G a b c p
  simp only [sum_add_distrib,hit_sum,sum_const,smul_eq_mul,card_univ,mul_one] at total
  have small := t.little_inter crit nar le
  omega

end Erdos917.ContactCount
