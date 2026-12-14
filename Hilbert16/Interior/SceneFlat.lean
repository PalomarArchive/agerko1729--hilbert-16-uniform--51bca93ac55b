module

public import Hilbert16.Interior.SceneSplitCorrection
public import Hilbert16.Interior.SceneAttach

@[expose] public section

/-!
# Flat annular slopes away from mixed resonances

This includes an arbitrarily small slope. Reparametrize
the vertical coordinate by the pure-state reciprocal.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Diagonal
variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)

theorem Sheet.flat_price (hl : A.l = 0) (hk : A.k = 0) (x) : A.price x = A.B x.1 := by
  simp [price,hl,hk]

namespace Split
open Hilbert16.Interior.Scene.Affine

def base (w : S A) := (A.f w)⁻¹
abbrev D₀ := Correction (u A) 0 (base A) A.point
def σ := A.f (A.point,0)

theorem invariant₀ (D : D₀ A) :
    ∃ R : RegularField d → ℝ, Tendsto (fun x => R x.1) U.tested (𝓝 (σ A)⁻¹) ∧
      ∀ᶠ x in U.tested, R x.1 = D.unit (current A x).1 := by
  obtain ⟨R,hr⟩ := invariant_at D
  have he : ∀ᶠ x in U.tested, R (target A x.1).1 = D.unit (current A x).1 := by
    filter_upwards [(limit A).fst_nhds.eventually hr] with x hx
    rw [← hx _ _ (pure A x)]
    simp [Correction.invariant,Correction.unit,divisor,pure]
  have ht := D.analytic_unit.continuousAt.tendsto.comp (limit A).fst_nhds
  have hh : D.unit (A.point,0) = (σ A)⁻¹ := by
    simpa [Correction.unit,divisor,base,σ] using D.origin.self_of_nhds.1.symm
  rw [hh] at ht
  exact ⟨fun p => R (target A p).1,ht.congr' (he.mono fun _ h => h.symm),he⟩

theorem velocity (D : D₀ A) {R : RegularField d → ℝ}
    (hl : A.l = 0) (hk : A.k = 0)
    (he : ∀ᶠ x in U.tested, R x.1 = D.unit (current A x).1) :
    ∀ᶠ x in U.tested, let w := shift A D (current A x)
      factor A D (reset w) = 1 ∧ speed (time A D) x (x.1.V x.2) =
      (A.B x.1/R x.1)*factor A D w*speed A.t x (x.1.V x.2) := by
  have hf := (A.analytic.continuousAt.tendsto.comp (limit A).fst_nhds).eventually_ne A.active
  filter_upwards [he,hf,(limit A).fst_nhds.eventually D.near,A.motion,jacobian A D] with x he hf hs hm hd
  refine ⟨factor_reset A D x hs hf,?_⟩
  change speed A.v x _ = A.price x*A.f (A.current x)*speed A.t x _ at hm
  have h := hs.factor
  rw [← he] at h
  have hh := hs.nonzero
  rw [← he] at hh
  have h₀ : D.rate (current A x).1 = (A.f (current A x).1)⁻¹/R x.1 :=
    (eq_div_iff hh).mpr ((mul_comm ..).trans h.symm)
  rw [hd.2.2,hm,A.flat_price hl hk,factor_full A D x hs,h₀]
  ring

theorem affine {l : ℝ} (hl : A.l = 0) (hk : A.k = 0) (ht : Tendsto A.price U.tested (𝓝 l))
    (h : ∀ i, A.r i ≠ 0 → (A.r i:ℝ)+(A.β i:ℝ)*(σ A*l) ≠ 0) : Nonempty (Data U) := by
  obtain ⟨D⟩ : Nonempty (D₀ A) := Diagonal.correction _ _ (A.analytic.inv A.active) (inv_ne_zero A.active)
  obtain ⟨R,hR,he⟩ := invariant₀ A D
  have hn : σ A ≠ 0 := A.active
  let b := fun p => A.B p/R p
  let c := fun p => b p/σ A
  have hm (p) : σ A*c p = b p := by unfold c; field_simp
  have hB := ht.congr' (.of_forall (A.flat_price hl hk))
  have hb : Tendsto (fun x => b x.1) U.tested (𝓝 (σ A*l)) := by
    convert hB.div hR (inv_ne_zero hn) using 1
    simp [mul_comm]
  have hc : Tendsto (fun x => c x.1) U.tested (𝓝 l) := by
    simpa [hn] using hb.div_const (σ A)
  have hp : ∀ᶠ x in U.tested, 0 < c x.1 := by
    have hh : 0 < (σ A)⁻¹*σ A := by simp [hn]
    filter_upwards [A.positive,(hR.mul_const (σ A)).eventually_const_lt hh] with x ha hr
    unfold c b
    rw [div_div]
    exact div_pos ha hr
  let a := fun p => attach (target A p) (b p)
  have hval (x) : Affine.current (u A) (r A) (β A) (a x.1) (A.t x) (time A D x) =
      attach (shift A D (current A x)) (b x.1) := by rw [show a x.1 = _ from rfl,attach_current,shifted]
  refine ⟨⟨A.t,time A D,A.dir,frame A D,(A.smooth.and (jacobian A D)).mono (fun _ h => ⟨h.1.1,h.2.1⟩),
    pack (A.Q.X × ℝ),A.n,A.n,a,u A,r A,β A,(A.point,σ A*l),
    (attach_limit (shift_limit A D) hb).congr' (.of_forall fun x => (hval x).symm),
    σ A,c,l,hp,hc,hn,slow A,?_,linked (factor A D),analytic_linked (analytic_factor A D),?_⟩⟩
  · intro i; rw [mul_assoc]; exact quick A h i
  filter_upwards [velocity A D hl hk he] with x hx
  dsimp only [pack]
  rw [hval x,hm]
  let w := shift A D (current A x)
  change speed (time A D) x _ = (b x.1+(b x.1*factor A D w-b x.1*factor A D (reset w)))*_
  rw [hx.1,hx.2]
  unfold b w
  ring

end Split

theorem Sheet.flat {l : ℝ} (hl : A.l = 0) (hk : A.k = 0) (ht : Tendsto A.price U.tested (𝓝 l))
    (h : ∀ i, A.r i ≠ 0 → (A.r i:ℝ)+(A.β i:ℝ)*(A.f (A.point,0)*l) ≠ 0) : covered U :=
  (Split.affine A hl hk ht h).some.covered

theorem Sheet.flat_small (hl : A.l = 0) (hk : A.k = 0) (ht : Tendsto A.price U.tested (𝓝 0)) : covered U :=
  A.flat hl hk ht (by simp)

end Hilbert16.Interior.Scene
