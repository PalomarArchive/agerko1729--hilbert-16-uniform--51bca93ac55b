module

public import Hilbert16.Interior.SceneAction

@[expose] public section

/-! # The powers and exponential factors of a large-action annulus -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.High
open Dulac Diagonal Hilbert16.Interior.Additive Hilbert16.Interior.Scene.Affine

variable {Q : Type} {m n : ℕ} (u : Fin m → ℚ) (r β : Fin n → ℚ)
  (e : Bool) (hu : ∀ i, u i ≠ 0) (hr : ∀ i, r i ≠ 0)

def quick : Profile n := profile (fun i => orient e (r i)/4)
  (fun i => div_ne_zero (orient_ne (hr i) _) (by norm_num))
def weights : Amplitudes n := fun i => β i

theorem scaled (i) : rate ((quick r e hr).endAt i) (4*(quick r e hr).r i) = (r i:ℝ)*sign e := by
  have h (q : ℚ) : rate (direction q) (4*|(q:ℝ)|) = 4*(q:ℝ) := by
    rw [show rate (direction q) (4*|(q:ℝ)|) = 4*rate (direction q) |(q:ℝ)| by
      cases direction q <;> simp [rate],direction_rate]
  simp only [quick,profile,h]
  cases e <;> simp [sign,orient] <;> ring

def base (e : Bool) (γ w : ℝ) := sign e*(w+γ*Real.log w)
def view (a : Annulus.Info Q m n) (w : ℝ) : W Q m n :=
  ((a.1.1,(ListData.slow (profile u hu)).val a.1.2 a.2.2 w),
   (ListData.quick (quick r e hr) (weights β)).val a.2.1 a.2.2 w)

theorem fields (a : W Q m n) (γ s w : ℝ) :
    view u r β e hu hr (args 0 r a γ s) w = current u r β a (s+base e γ w) (Real.log w) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_)
  · have h₀ (b : Bool) : rate b 0 = 0 := by cases b <;> simp [rate]
    simp [view,ListData.val,ListData.slow,profile,direction_rate,h₀,monomial,args,slide,current,monomials]
  simp only [view,ListData.val,ListData.quick,scaled,weights,monomial,args,slide,current,monomials,joint,
    mul_assoc,← Real.exp_add,base]
  congr 2; ring

theorem slide_first (a : W Q m n) (t v s : ℝ) :
    slide 0 r (current u r β a t v) s = current u r β a (t+s) v := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_)
  · simp [slide,current,monomials]
  simp only [slide,current,monomials,joint,mul_assoc,← Real.exp_add]
  congr 2; ring

theorem field_eq (F : W Q m n → ℝ) (a : W Q m n) (γ s w t : ℝ) :
    Annulus.velocity (profile u hu) (quick r e hr) (weights β) (Affine.kernel 0 r F)
      (args 0 r a γ s) w (t-base e γ w-s) =
        F (current u r β a t (Real.log w))-F (reset (current u r β a t (Real.log w))) := by
  let x := view u r β e hu hr (args 0 r a γ s) w
  let z := t-base e γ w-s
  have he : slide 0 r x z = current u r β a t (Real.log w) := by
    unfold x
    rw [fields,slide_first,show s+base e γ w+z = t by unfold z; ring]
  change F (slide 0 r x z) - F (slide 0 r (reset x) z) = _
  rw [slide_reset,he]

def normed (u : Fin m → ℚ) (l : ℚ) := fun i => u i/l

theorem powers (a : W Q m n) (l : ℚ) (hl : l ≠ 0) (k t v : ℝ) (hk : 0 < k) :
    current (normed u l) r (normed β l) (slide (normed u l) (normed β l) a (-Real.log k)) t
      (Real.log (k*Real.exp ((l:ℝ)*v))) = current u r β a t v := by
  have hl' : (l:ℝ) ≠ 0 := by exact_mod_cast hl
  rw [Real.log_mul hk.ne' (Real.exp_ne_zero _),Real.log_exp]
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_) <;>
    simp only [current,slide,monomials,joint,normed,Rat.cast_div,mul_assoc,← Real.exp_add] <;>
    congr 2 <;> field_simp <;> ring

end Hilbert16.Interior.Scene.High
