module

public import Hilbert16.Realization.Moving.Order
public import Hilbert16.Maximum.Window

@[expose] public section

/-! An edge estimate uniform for moving paths. Multiplication
by a bounded holomorphic function and subtraction of a constant
preserve the interior estimates used here. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

open CauchyGreen

variable {C : ℝ} {c : ℂ}

def edge (i : Fin (n+1)) (ε : ℝ) (x : β) : Set ℂ :=
  {z ∈ T.core i ε x | |z.im| = L.innerLevel (T.a x) (T.b x) i B ε z.re}

lemma edge_core (k i ε) : T.points k (T.edge i ε) ≤ T.points k (T.core i ε) :=
  T.points_le le_rfl ((T.here _ _).mono fun _ h => h.1.1)

lemma edge_collar (k i) (he : ε ∈ Ioc (0:ℝ) 1) : T.points k (T.edge i ε) ≤ T.points k (T.collar i ε) :=
  T.points_le le_rfl ((T.here _ _).mono fun x h => ((T.D x.1).levels i he).edge _ h.1.1 h.1.2)

def Growth (i : Fin (n+1)) (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) : Prop :=
  ∃ H ≥ 0, ∃ K ≥ 0, ∀ᶠ x in T.points k O, ‖G x‖ ≤ Real.exp (H * (T.Z i x).re + K)

def Smooth (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) : Prop :=
  ∀ᶠ x in T.points k O, ContDiffAt ℝ 1 (sectionAt x.1 G) x.2

def Envelope (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) : Prop :=
  ∀ R : ℝ, ∀ᶠ x in T.points k O, ‖delta G x‖ ≤ Real.exp (-R-x.2.re)

structure Estimate (i : Fin (n+1)) (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) : Prop where
  smooth : T.Smooth k O G
  growth : T.Growth i k O G
  envelope : T.Envelope k O G

lemma core_high (he : ε ∈ Ioc (0:ℝ) 1) : ∀ᶠ x in T.points k (T.core i ε), 1 ≤ (T.Z i x).re := by
  filter_upwards [T.here _ _,((T.v_large i k (T.core i ε)).const_mul_atTop (half_pos he.1)).eventually_ge_atTop 1]
    with x hx ht
  let D := T.D x.1
  have hs := D.core_sector i he hx.1
  have hm := ((D.core_iff he).mp hx.1).2
  refine ht.trans (le_trans ?_ (D.strip _ _ hs).amplitude.1)
  change ε/2 * L.junctionWeight (T.a _) (T.b _) _ _ ≤ _
  rw [junctionWeight,← mul_div_assoc,div_le_iff₀ (D.rate_pos _ hs.1)]
  exact (by unfold TestPath.margin cosine at hm
            linarith [mul_le_mul_of_nonneg_left hm (Real.exp_pos (L.realPath (T.a x.1) (T.b x.1) i x.2.re)).le])

lemma Estimate.before [m.NeBot] {T : L.Moving m A B U p drift} (h : T.Estimate i k (T.core i ε) G)
    (he : ε ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C) (hb : ∀ᶠ x in T.points k (T.edge i ε), ‖G x‖ ≤ Real.exp C) :
    ∀ᶠ x in m, ∀ z ∈ T.core i ε x, T.stage k x+9 ≤ z.re → ‖G (x,z)‖ ≤ Real.exp (C + TestPath.shiftLoss B) := by
  obtain ⟨H,hH,K,hK,hg⟩ := h.growth
  have ht := (T.stage_large i k).eventually_ge_atTop ((H+K)/Real.cos (Real.pi/4))
  have hv := T.every.mp ((T.here k (T.zone i)).filter_mono (T.core_zone i k he))
  filter_upwards [hv,T.every.mp (T.core_high (i := i) (k := k) he),ht,T.every.mp h.smooth,T.every.mp (h.envelope 0),T.every.mp hg,T.every.mp hb]
    with x hv hh ht hs hd hg hb z hz hu
  have ho (z) (hz : z ∈ T.core i ε x) (hu : T.stage k x ≤ z.re) := ((T.D x).band i).W_inner (hv z hz hu).1
  exact (T.D x).shifted_proxy (G := sectionAt x G) he (T.back k x).le hH hK hC
    (ht.trans (by linarith [Real.add_one_le_exp (L.realPath (T.a x) (T.b x) i (T.stage k x)+1)]))
    hs (fun z hz hu => by simpa [delta] using hd z hz hu) hg (fun z hz hu he => hb z ⟨hz,he⟩ hu)
    ho (fun z hz hu => (T.D x).proxy_angle he hz (((T.D x).band i).inner (ho z hz hu)) (hh z hz hu)) hz hu

lemma Estimate.shift [m.NeBot] {T : L.Moving m A B U p drift} (h : T.Estimate i k (T.core i ε) G)
    (he : ε ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C) (hb : ∀ᶠ x in T.points k (T.edge i ε), ‖G x‖ ≤ Real.exp C) :
    ∀ᶠ x in T.points (k+1) (T.core i ε), ‖G x‖ ≤ Real.exp (C + TestPath.shiftLoss B) := by
  refine T.every.mpr ((h.before he hC hb).mono fun x hx z hz hu => hx z hz ?_)
  rw [T.shift] at hu
  linarith

lemma Estimate.subtract {T : L.Moving m A B U p drift} (h : T.Estimate i k O G)
    (hs : ∀ᶠ x in T.points k O, 0 ≤ (T.Z i x).re) (c : ℂ) :
    T.Estimate i k O (fun x => G x - c) := by
  refine ⟨h.smooth.mono (fun _ hg => hg.sub contDiffAt_const),?_,fun R => ?_⟩
  · obtain ⟨H,hH,K,hK,hg⟩ := h.growth
    refine ⟨H,hH,K+‖c‖+1,by positivity,?_⟩
    filter_upwards [hg,hs] with x hg hs
    let y := H*(T.Z i x).re+(K+‖c‖)
    have h₁ : ‖G x‖ ≤ Real.exp y := hg.trans (Real.exp_le_exp.mpr (by unfold y; linarith [norm_nonneg c]))
    have h₂ : ‖c‖ ≤ Real.exp y := by
      have hh := Real.add_one_le_exp y
      unfold y at hh ⊢
      linarith [mul_nonneg hH hs]
    rw [← add_assoc]
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans (TestPath.two_exp y))
  filter_upwards [h.smooth,h.envelope R] with x hg hd
  change ‖dbar (fun z => sectionAt x.1 G z - c) x.2‖ ≤ _
  have hh := ((hg.differentiableAt one_ne_zero).hasFDerivAt.sub_const c).fderiv
  unfold dbar
  rw [hh]
  exact hd

lemma Estimate.multiply {T : L.Moving m A B U p drift} (h : T.Estimate i k O G)
    (hf : ∀ᶠ x in T.points k O, AnalyticAt ℂ (sectionAt x.1 F) x.2)
    (hb : ∀ᶠ x in T.points k O, ‖F x‖ ≤ Real.exp C) : T.Estimate i k O (F*G) := by
  refine ⟨?_,?_,fun R => ?_⟩
  · filter_upwards [hf,h.smooth] with x hf hg
    exact (hf.restrictScalars (𝕜 := ℝ)).contDiffAt.mul hg
  · obtain ⟨H,hH,K,hK,hg⟩ := h.growth
    refine ⟨H,hH,K+|C|,by positivity,?_⟩
    filter_upwards [hb,hg] with x hb hg
    rw [Pi.mul_apply,norm_mul]
    refine (mul_le_mul hb hg (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [le_abs_self C]
  filter_upwards [hf,h.smooth,hb,h.envelope (R+C)] with x hf hg hb hd
  change ‖dbar (fun z => sectionAt x.1 F z * sectionAt x.1 G z) x.2‖ ≤ _
  rw [dbar_mul (hf.differentiableAt.restrictScalars ℝ) (hg.differentiableAt one_ne_zero),
    dbar_eq_zero hf.differentiableAt,mul_zero,add_zero,norm_mul]
  refine (mul_le_mul hb hd (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

def angle (i : Fin (n+1)) (x : β × ℂ) := (L.path (T.a x.1) (T.b x.1) i x.2).im

def proxyAngle (i : Fin (n+1)) (x : β × ℂ) := (((T.D x.1).band i).ψ x.2).im

lemma angle_error {x : β × ℂ} (hx : x.2 ∈ T.zone i x.1) :
    |T.proxyAngle i x - T.angle i x| ≤ 1/8 := by
  let P := (T.D x.1).band i
  unfold proxyAngle angle
  rw [← (T.D x.1).log i,← Complex.sub_im]
  exact ((Complex.abs_im_le_norm _).trans (P.log_error (P.W_outer hx))).trans (by norm_num)

def multiplier (i : Fin (n+1)) (u v : ℝ) (x : β × ℂ) :=
  Complex.exp (u - (v:ℂ)*Complex.I * ((T.D x.1).band i).ψ x.2)

lemma norm_multiplier (i u v x) : ‖T.multiplier i u v x‖ = Real.exp (u + v * T.proxyAngle i x) := by
  simp [multiplier,Complex.norm_exp,Complex.mul_re,Complex.mul_im,proxyAngle]

lemma multiplier_le (u v : ℝ) {x : β × ℂ} (hx : x.2 ∈ T.zone i x.1) :
    ‖T.multiplier i u v x‖ ≤ Real.exp (u + 3*|v|) := by
  rw [T.norm_multiplier,Real.exp_le_exp]
  have hs := (T.D x.1).zone_sector i hx
  have hh : |T.angle i x| ≤ 2 := le_trans hs.2.2 (by linarith [Real.pi_lt_four])
  have hp : |T.proxyAngle i x| ≤ 3 := by
    linarith [T.angle_error hx,abs_sub_abs_le_abs_sub (T.proxyAngle i x) (T.angle i x)]
  have h := mul_le_mul_of_nonneg_left hp (abs_nonneg v)
  rw [← abs_mul] at h
  linarith [le_abs_self (v*T.proxyAngle i x)]

lemma Estimate.amplify [m.NeBot] {T : L.Moving m A B U p drift} (h : T.Estimate i k (T.core i ε) G)
    (he : ε ∈ Ioc (0:ℝ) 1) (u v : ℝ) (c : ℂ) :
    T.Estimate i k (T.core i ε) (T.multiplier i u v * fun x => G x - c) := by
  have hs := (T.here k (T.zone i)).filter_mono (T.core_zone i k he)
  refine (h.subtract (hs.mono fun x hx => (T.D x.1).nonneg ((T.D x.1).zone_sector i hx.1)) c).multiply ?_
    (hs.mono fun _ hx => T.multiplier_le u v hx.1)
  filter_upwards [hs] with x hx
  let P := (T.D x.1).band i
  exact (analyticAt_const.sub (analyticAt_const.mul
    (P.log_smooth.2.analyticAt (P.innerOpen.mem_nhds (P.W_inner hx.1))))).cexp

end Hilbert16.Flags.Layout.Moving
