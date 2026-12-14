module

public import Hilbert16.Realization.Propagation

@[expose] public section

/-! A fixed forward shift removes the cost of the left edge of an
inner domain. Only the size required at its starting point depends
on the growth constants. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}

open Maximum CauchyGreen

variable {u v d H K C : ℝ} {G : ℂ → ℂ}

include D in
lemma advance_log_nine (i) (hu : -B ≤ u) (hv : u+9 ≤ v) :
    11/2 * L.realPath a b i u ≤ L.realPath a b i v := by
  let g := D.logRate i
  have hm := g.mono (convex_Ici _)
  have hd (x : ℝ) (hx : x ∈ Ici u) := g.first x (hu.trans hx)
  have h := (convex_Ici u).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (C := g.val u / 2) (fun x hx => by
      have hh : u ≤ x := interior_subset hx
      rw [(hd x hh).deriv]
      linarith [hm hu (hu.trans hh) hh,g.lower x (hu.trans hh)])
    u (mem_Ici.mpr le_rfl) v (mem_Ici.mpr (by linarith)) (by linarith)
  change 11/2*g.val u ≤ g.val v
  linarith [mul_le_mul_of_nonneg_left (show 9 ≤ v-u by linarith) (half_pos (g.pos hu)).le]

include D in
lemma advance_log (i) (hu : -B ≤ u) (hv : u+10 ≤ v) :
    6 * L.realPath a b i u ≤ L.realPath a b i v := by
  have he := D.advance_log_nine i hu (show u+9 ≤ v-1 by linarith)
  let g := D.logRate i
  have hm := g.mono (convex_Ici _)
  have hh := Defects.difference_le (f := fun t => (g.val u/2)*t) (g := g.val)
    (C := 1) (show v-1 ≤ v by linarith) (fun t _ => (hasDerivAt_id t).const_mul _)
    (fun t ht => g.first t (by change -B ≤ t; linarith [ht.1])) (fun t ht => by
      have h : u ≤ t := by linarith [ht.1]
      linarith [hm hu (hu.trans h) h,g.lower t (hu.trans h)])
  change 11/2*g.val u ≤ g.val (v-1) at he
  change 6*g.val u ≤ g.val v
  linarith

def shiftLoss (B : ℝ) := 2*Real.log (1+correctionConstant*Real.exp B*5)+1

lemma shiftLoss_nonneg (B : ℝ) : 0 ≤ shiftLoss B := by
  have := correctionConstant_nonneg
  have h := Real.log_nonneg (show (1:ℝ) ≤ 1+correctionConstant*Real.exp B*5 from
    le_add_of_nonneg_right (by positivity))
  unfold shiftLoss
  linarith

lemma core_angle (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∈ D.core i ε) :
    |(ε/8)*z.im| ≤ (Real.pi/2 - |(L.path a b i z).im|)/2 := by
  have hm := (D.innerBand i he).margin z hz
  have hs := (D.innerBand i he).sector z hz
  rw [D.log] at hm hs
  have hh := (cos_right_angle (abs_nonneg _) hs).2
  rw [Real.cos_abs] at hh
  rw [abs_mul,abs_of_pos (div_pos he.1 (by norm_num))]
  linarith

/-- The additive error is independent of the interior growth.
This pointwise form works on a receding family of paths. -/
theorem shifted_proxy (he : ε ∈ Ioc (0:ℝ) 1) (hd : -B ≤ d) (hH : 0 ≤ H) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hh : (H+K)/Real.cos (Real.pi/4) ≤ Real.exp (L.realPath a b i d+1))
    (hs : ∀ z ∈ D.core i ε, d ≤ z.re → ContDiffAt ℝ 1 G z)
    (hb : ∀ z ∈ D.core i ε, d ≤ z.re → ‖dbar G z‖ ≤ Real.exp (-z.re))
    (hg : ∀ z ∈ D.core i ε, d ≤ z.re → ‖G z‖ ≤ Real.exp (H * L.reScale a b i z + K))
    (hf : ∀ z ∈ D.core i ε, d ≤ z.re → |z.im| = L.innerLevel a b i B ε z.re → ‖G z‖ ≤ Real.exp C)
    (hin : ∀ z ∈ D.core i ε, d ≤ z.re → z ∈ (D.band i).D)
    (hang : ∀ z ∈ D.core i ε, d ≤ z.re → |(ε/8)*z.im| ≤ (Real.pi/2- |((D.band i).ψ z).im|)/2)
    (hz : z ∈ D.core i ε) (hr : d+9 ≤ z.re) : ‖G z‖ ≤ Real.exp (C+shiftLoss B) := by
  let v := L.innerLevel a b i B ε
  let X := L.realPath a b i d+1+1/8
  have hx : 16 ≤ L.realPath a b i d := (D.rates i _ hd).large
  have ht := D.levels i he
  have hp (u) (hu : d ≤ u) := ht.pos u (hd.trans hu)
  have hcl : closure (tube d v) = closedTube d v := closure_tube ht.continuous hp
  have ho : tube d v ⊆ closedTube d v := fun _ hz => ⟨hz.1.le,hz.2.le⟩
  have hl : closedTube d v ⊆ D.core i ε := fun _ hz => ⟨hd.trans hz.1,hz.2⟩
  let P := D.band i
  have hdom (z) (hz : z ∈ closedTube d v) : z ∈ P.D := hin z (hl hz) hz.1
  have hout (z) (hz : z ∈ closedTube d v) := P.inner (hdom z hz)
  have hhi (z) (hz : z ∈ closedTube d v) := P.log_smooth.2.analyticAt (P.innerOpen.mem_nhds (hdom z hz))
  have herr (z) (hz : z ∈ closedTube d v) : |(P.ψ z).re - (L.path a b i z).re| ≤ 1/8 := by
    rw [← D.log i,← Complex.sub_re]
    exact ((Complex.abs_re_le_norm _).trans (P.log_error (hout z hz))).trans (by norm_num)
  have hsm (z) (hz : z ∈ closedTube d v) := hs z (hl hz) hz.1
  let J : Inner G := {
    Ω := tube d v
    b := d
    w := 4
    hw := by norm_num
    ho := tube_isOpen ht.continuous
    strip := by
      intro z hz
      have hh := ht.short z (hl (ho hz))
      have hm : 1 ≤ L.rate a b i z.re := (D.logRate i).fast (hd.trans hz.1.le)
      exact ⟨hz.1,by linarith [le_mul_of_one_le_right (abs_nonneg z.im) hm]⟩
    hF := fun _ hz => (hsm _ (ho hz)).contDiffWithinAt
    cont := fun _ hz => (hsm _ (hcl ▸ hz)).continuousAt.continuousWithinAt
    M := 1
    hM := one_pos.le
    envelope := fun z hz => by simpa using hb z (hl (ho hz)) hz.1.le
    ψ := P.ψ
    hψ := ⟨fun _ hz => (hhi _ (ho hz)).differentiableAt.differentiableWithinAt,
      fun _ hz => (hhi _ (hcl ▸ hz)).continuousAt.continuousWithinAt⟩
    escape := P.scale_escapes (fun z hz => hout z (ho hz)) ((D.innerBand i he).escape.mono (ho.trans hl))
    a := ε/8
    ha := div_pos he.1 (by norm_num)
    angle := fun _ hz => hang _ (hl (hcl ▸ hz)) (hcl ▸ hz).1
    A := H
    B := K+H
    hA := hH
    hB := add_nonneg hK hH
    growth := by
      intro z hz
      have ht := (abs_le.mp (P.scale.re_error z)).1
      change -P.δ ≤ (P.scale.func z).re - (Complex.exp (P.f z)).re at ht
      rw [show P.f z = _ from congrFun (D.log i) z] at ht
      rw [P.exp_ψ (hout z (ho hz))]
      refine (hg z (hl (ho hz)) hz.1.le).trans (Real.exp_le_exp.mpr ?_)
      have ht' : L.reScale a b i z ≤ (P.scale.func z).re+1 := by unfold reScale; linarith [P.δ_small]
      linarith [mul_le_mul_of_nonneg_left ht' hH]
    C := C
    hC := hC
    X := X
    L := (H+K)*Real.exp X
    hL := by positivity
    boundary := by
      intro z hz
      rw [frontier_tube ht.continuous hp] at hz
      obtain ⟨hz,ht'⟩ := hz
      rcases ht' with hleft | hright
      · have hh := (abs_le.mp (D.strip i z (D.core_sector _ he (hl hz))).real_error).2
        change (L.path a b i z).re - L.realPath a b i z.re ≤ 1 at hh
        rw [hleft] at hh
        have hp : (L.path a b i z).re ≤ X := by unfold X; linarith
        have hv := (le_abs_self _).trans (Complex.abs_re_le_norm (Complex.exp (L.path a b i z)))
        rw [Complex.norm_exp] at hv
        have h₁ := mul_le_mul_of_nonneg_left (hv.trans (Real.exp_le_exp.mpr hp)) hH
        have h₂ := le_mul_of_one_le_right hK (Real.one_le_exp (show 0 ≤ X by unfold X; linarith))
        exact .inr ⟨by unfold X; linarith [(abs_le.mp (herr z hz)).2],(hg z (hl hz) hz.1).trans (Real.exp_le_exp.mpr (by unfold reScale; linarith))⟩
      exact .inl (hf z (hl hz) hz.1 hright) }
  rcases hz.2.eq_or_lt with hv | hv
  · exact (hf z hz (by linarith) hv).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (shiftLoss_nonneg _)))
  have ht : 5*X ≤ (P.ψ z).re := by
    have ht := (abs_le.mp (D.strip i z (D.core_sector _ he hz)).real_error).1
    unfold X
    linarith [D.advance_log_nine i hd hr,(abs_le.mp (herr z ⟨by linarith,hz.2⟩)).1]
  have hh := hh.trans (Real.exp_le_exp.mpr (show L.realPath a b i d+1 ≤ X by unfold X; linarith))
  have hleft : J.left z ≤ 1 := by
    change (H+K)*Real.exp X/Real.cos (Real.pi/4)*Real.exp ((X-(P.ψ z).re)/2) ≤ 1
    rw [mul_div_right_comm]
    calc
      _ ≤ Real.exp X * Real.exp X * Real.exp ((X-(P.ψ z).re)/2) := by gcongr
      _ ≤ 1 := by rw [← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]; linarith
  have hcost : J.loss ≤ Real.log (1+correctionConstant*Real.exp B*5) := by
    have := correctionConstant_nonneg
    change Real.log (1+correctionConstant*1*Real.exp (-d)*(1+4)) ≤ _
    rw [mul_one,show (1:ℝ)+4 = 5 by norm_num]
    gcongr
    linarith
  exact (J.growth_bound ⟨by linarith,hv⟩).trans (Real.exp_le_exp.mpr (by
    change C+2*J.loss+J.left z ≤ C+shiftLoss B
    unfold shiftLoss
    linarith))

lemma proxy_angle (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∈ D.core i ε) (ho : z ∈ (D.band i).O)
    (hh : 1 ≤ L.reScale a b i z) : |(ε/8)*z.im| ≤ (Real.pi/2- |((D.band i).ψ z).im|)/2 := by
  let P := D.band i
  have hm := (D.innerBand i he).margin z hz
  have hs := (D.innerBand i he).sector z hz
  apply P.inner_angle ho
  unfold reScale at hh
  rw [← D.log i,Complex.exp_re] at hh
  have ht : Real.exp (-(P.f z).re) ≤ Real.cos (P.f z).im := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact hh
  have ha := (cos_right_angle (abs_nonneg _) hs).2
  rw [Real.cos_abs] at ha
  rw [abs_mul,abs_of_pos (div_pos he.1 (by norm_num))]
  dsimp only [P] at *
  linarith [Real.exp_pos (-((D.band i).f z).re),
    mul_le_mul_of_nonneg_right (D.band i).δ_small (Real.exp_pos (-((D.band i).f z).re)).le]

theorem shifted_nine (D : L.TestPath a b A B U p) (he : ε ∈ Ioc (0:ℝ) 1) (hd : -B ≤ d) (hH : 0 ≤ H) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hh : (H+K)/Real.cos (Real.pi/4) ≤ Real.exp (L.realPath a b i d+1))
    (hs : ∀ z ∈ D.core i ε, d ≤ z.re → ContDiffAt ℝ 1 G z)
    (hb : ∀ z ∈ D.core i ε, d ≤ z.re → ‖dbar G z‖ ≤ Real.exp (-z.re))
    (hg : ∀ z ∈ D.core i ε, d ≤ z.re → ‖G z‖ ≤ Real.exp (H * L.reScale a b i z + K))
    (hf : ∀ z ∈ D.core i ε, d ≤ z.re → |z.im| = L.innerLevel a b i B ε z.re → ‖G z‖ ≤ Real.exp C)
    (hz : z ∈ D.core i ε) (hr : d+9 ≤ z.re) : ‖G z‖ ≤ Real.exp (C+shiftLoss B) := by
  have hu := (D.levels i he).inside ((D.inner i).trans (D.outer i))
  refine D.shifted_proxy he hd hH hK hC hh hs hb hg hf (fun _ hz _ => hu hz) ?_ hz hr
  intro w hw _
  apply (D.band i).inner_angle ((D.band i).inner (hu hw))
  rw [D.zero,D.log]
  linarith [D.core_angle he hw]

theorem shifted (D : L.TestPath a b A B U p) (he : ε ∈ Ioc (0:ℝ) 1) (hd : -B ≤ d) (hH : 0 ≤ H) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hh : (H+K)/Real.cos (Real.pi/4) ≤ Real.exp (L.realPath a b i d+1))
    (hs : ∀ z ∈ D.core i ε, d ≤ z.re → ContDiffAt ℝ 1 G z)
    (hb : ∀ z ∈ D.core i ε, d ≤ z.re → ‖dbar G z‖ ≤ Real.exp (-z.re))
    (hg : ∀ z ∈ D.core i ε, d ≤ z.re → ‖G z‖ ≤ Real.exp (H * L.reScale a b i z + K))
    (hf : ∀ z ∈ D.core i ε, d ≤ z.re → |z.im| = L.innerLevel a b i B ε z.re → ‖G z‖ ≤ Real.exp C)
    (hz : z ∈ D.core i ε) (hr : d+10 ≤ z.re) : ‖G z‖ ≤ Real.exp (C+shiftLoss B) := by
  exact D.shifted_nine he hd hH hK hC hh hs hb hg hf hz (by linarith)

end Hilbert16.Flags.Layout.TestPath
