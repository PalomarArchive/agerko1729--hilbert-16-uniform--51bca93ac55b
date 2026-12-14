module

public import Hilbert16.Interior.FarTerms

@[expose] public section

/-! # Annular identity and logarithmic state derivative -/

noncomputable section
open Set Metric
namespace Hilbert16.Interior.Poles.Choice
open Scalar Base

variable {m : ℕ} (F : Choice m)

def move (w : Input m) (t : ℂ) : Input m :=
  (w.1,fun j => w.2.1 j*(t^j.val / t^F.dominant.val),fun j => if F.large j then w.2.2 j*t else w.2.2 j/t)

theorem at_one (w : Input m) : F.move w 1 = w := by simp [move]

theorem move_packet (U : Signal m → ℂ) (n b : Coeff m) (u t : ℂ) :
    F.move (F.packet U n b u) t = F.packet U n b (u*t) := by
  unfold move packet
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · simp only [relative,centerTerm]
    split
    · simp
    rw [mul_pow,mul_pow,div_mul_div_comm,mul_assoc,mul_assoc]
  simp only [ratio]
  split <;> simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

theorem move_rate (w : Input m) : HasDerivAt (F.move w) (F.velocity w) 1 := by
  have ht := hasDerivAt_id (1:ℂ)
  refine (hasDerivAt_const _ w.1).prodMk ((hasDerivAt_pi.mpr fun j => ?_).prodMk (hasDerivAt_pi.mpr fun j => ?_))
  · have h := ((ht.pow j.val).div (ht.pow F.dominant.val) (by simp)).const_mul (w.2.1 j)
    simpa [mul_comm] using h
  by_cases h : F.large j
  · simpa [h] using ht.const_mul (w.2.2 j)
  simpa [h] using (hasDerivAt_const _ (w.2.2 j)).fun_div ht (by simp)

theorem derivative (U : Signal m → ℂ) (n b : Coeff m) (u : ℂ) (h : F.bottom (F.packet U n b u) ≠ 0) :
    HasDerivAt (fun t : ℂ => F.shape (F.packet U n b (u*t))) (F.variation (F.packet U n b u)) 1 := by
  let w := F.packet U n b u
  have ha : AnalyticAt ℂ F.shape (F.move w 1) := by rw [at_one]; exact F.analytic_shape h
  have he := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt _ (F.move_rate w)
  simpa only [variation,at_one,Function.comp_def,w,move_packet] using he

variable {ε : ℝ} {A : Code m ε} {p : Connector.Data m} {I : Set ℝ} (B : Slice p I A)

theorem physical_inside {x u H δ : ℝ} (hx : x ∈ A.region p) (hu : 0 < u) (hh : 0 < H)
    (hε : ε ≤ δ) (hδ : H⁻¹ ≤ δ) (hf : Far A p F.ray x u H F.dominant F.large) :
    F.physical A p x u ∈ closedBall (defaultAt m) δ := by
  obtain ⟨_,_,hn,hb⟩ := F.bounds hu hh hf.1 hf.2
  exact F.inside (fun i => (A.close _ hx i).le.trans hε) (hn.trans hδ) (hb.trans hδ)

theorem annulus {x u H : ℝ} (hx : x ∈ I) (hu : 0 < u) (hh : 0 < H) (hd : F.degree = B.degree)
    (hf : Far A p F.ray x u H F.dominant F.large) :
    let den := F.ray.translated (specialize p.1 x) (B.roots x)
    let num := F.ray.cleared (specialize p.1 x) (specialize p.2 x) (B.roots x) (Poles.velocity B.roots x)
    poly num u / poly den u = (F.leadingRatio A).eval p (A.clock p x) u * F.shape (F.physical A p x u) := by
  obtain ⟨hn,hb,_,_⟩ := F.bounds hu hh hf.1 hf.2
  let n := rawNum A p F.ray x
  let b := rawPole A p F.ray x
  let a := A.bare p x (.leading F.degree)
  let U := A.unit p x
  have he (i) : A.bare p x i*U i = values p B.roots x i := congrFun (B.agrees hx) _
  have hl : ListAt (specialize p.1 x) (B.roots x) F.degree := hd.symm ▸ B.moving.factor x hx
  have h₁ : F.centerTerm n u * F.top (F.physical A p x u) =
      poly (F.ray.cleared (specialize p.1 x) (specialize p.2 x) (B.roots x) (Poles.velocity B.roots x)) u := by
    refine (F.top_eq (U := U) (b := b) hn).trans ?_
    exact congrArg (fun c => poly c u) (funext fun j => he (.num F.ray j))
  have h₂ : F.baseDen a b u * F.bottom (F.physical A p x u) =
      poly (F.ray.translated (specialize p.1 x) (B.roots x)) u := by
    rw [F.ray.factor hl]
    refine (F.bottom_eq (n := n) (U := U) a (u := (u:ℂ)) (by exact_mod_cast hu.ne') hb).trans ?_
    have hv (i) : b i * U (.pole F.ray i) = F.ray.poleAt (B.roots x) i := he (.pole F.ray i)
    have ha : a * U (.leading F.degree) = specialize p.1 x F.degree := he (.leading F.degree)
    rw [ha]
    change _ * ∏ j : Fin F.degree.val, ((u:ℂ)-b (index F.degree j)*U (.pole F.ray (index F.degree j))) = _
    simp only [hv]
  dsimp only
  rw [eval_leading _ _ _ (B.region hx).1 hu,shape,div_mul_div_comm,← h₁,← h₂]

end Hilbert16.Interior.Poles.Choice
