import Erdos917.DoublePrice

/-!
# The weighted estimate on supports of size at most three
-/

namespace Erdos917.Concentration
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {F : SimpleGraph V} {c : V → ℝ}
    {S W : Finset V} {p g : ℝ} {w : V → ℝ}

theorem Prices.double_small (a : Prices F c W p p)
    (inside : S ⊆ W) (cl : Complete F S)
    (non : ∀ x ∈ S, 0 ≤ w x) (mass : (∑ x ∈ S, w x) = g) :
    3*score F c S w ≤ 2*(g-p)^2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp only [score,sum_empty,mul_zero]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hxc := a.non x (inside hx)
  rcases (S.erase x).eq_empty_or_nonempty with e | ⟨y,hy⟩
  · have eq : S = {x} := by rw [← insert_erase hx,e,insert_empty_eq]
    have a1 := non x hx
    rw [eq]
    simp only [score,row,sum_singleton,F.irrefl,if_false]
    linarith only [mul_nonneg a1 hxc,sq_nonneg (g-p)]
  have yx := (mem_erase.mp hy).1
  have yS := (mem_erase.mp hy).2
  have hyc := a.non y (inside yS)
  have xy := cl x hx y yS yx.symm
  have pr := a.edge x (inside hx) y (inside yS) xy
  rcases ((S.erase x).erase y).eq_empty_or_nonempty with e | ⟨z,hz⟩
  · have eq : S = {x,y} := by
      conv_lhs => rw [← insert_erase hx,← insert_erase hy,e,insert_empty_eq]
    have pair := price_pair (non x hx) (non y yS) hxc hyc pr
    rw [eq] at mass ⊢
    simp only [score,row,sum_insert,mem_singleton,yx.symm,not_false_eq_true,sum_singleton,
      F.irrefl,xy,xy.symm,if_false,if_true] at mass ⊢
    rw [← mass]
    linarith only [pair,sq_nonneg (w x+w y-p)]
  have zy := (mem_erase.mp hz).1
  have hzx := (mem_erase.mp hz).2
  have zx := (mem_erase.mp hzx).1
  have zS := (mem_erase.mp hzx).2
  have xz := cl x hx z zS zx.symm
  have yz := cl y yS z zS zy.symm
  have e : (((S.erase x).erase y).erase z) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨tz,h1⟩ := mem_erase.mp ht
    obtain ⟨ty,h2⟩ := mem_erase.mp h1
    obtain ⟨tx,tS⟩ := mem_erase.mp h2
    exact a.forbid x (inside hx) y (inside yS) z (inside zS) t (inside tS) xy xz
      (cl x hx t tS tx.symm) yz (cl y yS t tS ty.symm) (cl z zS t tS tz.symm)
  have eq : S = {x,y,z} := by
    conv_lhs => rw [← insert_erase hx,← insert_erase hy,← insert_erase hz,e,insert_empty_eq]
  have tri := a.triple x (inside hx) y (inside yS) z (inside zS) xy xz yz
  rw [eq] at mass ⊢
  simp only [score,row,sum_insert,mem_insert,mem_singleton,yx.symm,zx.symm,zy.symm,
    not_false_eq_true,false_or,sum_singleton,F.irrefl,xy,xy.symm,xz,xz.symm,yz,yz.symm,
    if_false,if_true] at mass ⊢
  have bill := double_price (non x hx) (non y yS) (non z zS) hxc hyc
    (a.non _ (inside zS)) pr (a.edge _ (inside hx) _ (inside zS) xz)
    (a.edge _ (inside yS) _ (inside zS) yz) tri
  rw [← mass]
  linarith only [bill]

theorem Prices.double_bound (a : Prices F c W p p)
    (non : ∀ x ∈ W, 0 ≤ w x) (mass : (∑ x ∈ W, w x) = g) :
    3*score F c W w ≤ 2*(g-p)^2 := by
  obtain ⟨S,sub,cl,u,ok,sum,le⟩ := on_clique F c non
  exact (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 3)).trans
    (a.double_small sub cl ok (sum.trans mass))

end Erdos917.Concentration