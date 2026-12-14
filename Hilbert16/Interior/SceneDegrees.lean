module

public import Hilbert16.Interior.SceneBoost
public import Hilbert16.Interior.SceneReduced

@[expose] public section

/-! # Degree bounds with and without the linear correction -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Scalar

variable {m : ℕ} {a : Coeff m} {i : Fin (m+1)}

theorem raise_one (k : Fin (m+1+1)) : raise (ones m) k = if k.val = 1 then 1 else 0 := by
  induction k using Fin.cases with
  | zero => simp [raise]
  | succ i => simp [raise,ones]

theorem Leading.append (h : Leading a i) : Leading (Scalar.append a) i.castSucc := by
  refine ⟨fun k => ?_,by simpa [Scalar.append] using h.active⟩
  induction k using Fin.lastCases with
  | last => simp [Scalar.append]
  | cast k => intro hk; simpa [Scalar.append] using h.higher k hk

theorem Leading.correct (h : Leading a i) (hi : 1 < i.val) (g : ℂ) :
    Leading (boosted a (ones m) 1 g) i.castSucc := by
  have he (k : Fin (m+1+1)) (hk : i.castSucc ≤ k) :
      boosted a (ones m) 1 g k = Scalar.append a k := by
    have hn : k.val ≠ 1 := (hi.trans_le hk).ne'
    simp [boosted,raise_one,hn]
  exact ⟨fun k hk => (he k hk.le).trans (h.append.higher k hk),by rw [he _ le_rfl]; exact h.append.active⟩

theorem Reduced.append_drop {j : Fin m} (h : Reduced a j) (y : ℂ) {k : Fin (m+1+1)}
    (ho : Order (shift (boosted a (ones m) 1 0) y) k) : k.val < j.val+1 := by
  simp only [boosted,one_smul,zero_smul,sub_zero] at ho
  refine h.toLeading.append.drop (j := j.castSucc.castSucc) rfl (by simpa [append] using h.penultimate) ?_ y ho
  obtain ⟨l,hl,hn⟩ := h.lower
  exact ⟨l.castSucc,hl,by simpa [append] using hn⟩

theorem small_boost {g : ℂ} (hg : g ≠ 0) (a : Coeff m) :
    Leading (boosted a (ones m) 0 g) (Fin.succ 0) := by
  refine ⟨fun k hk => ?_,by simpa [boosted,raise_one] using hg⟩
  have hn : k.val ≠ 1 := (show 1 < k.val from hk).ne'
  simp [boosted,raise_one,hn]

end Hilbert16.Interior.Scene

