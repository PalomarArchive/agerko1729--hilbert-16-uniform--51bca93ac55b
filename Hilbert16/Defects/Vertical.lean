module

public import Hilbert16.Flags.RealJets
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

/-! The vertical Taylor bound (5.8) for cutoff defects. A dependent
logarithm is evaluated on the slab of its leading scale. This slab can
be much wider than the one determined by the logarithm's own rate. -/

noncomputable section

open Filter Asymptotics Function Set Complex Topology

namespace Hilbert16.Flags

lemma even_taylor {f : ℝ → ℝ} {v C : ℝ} (he : (fun x => f (-x)) =ᶠ[𝓝 0] f)
    (hf : ∀ x, |x| ≤ |v| → ContDiffAt ℝ 2 f x ∧ |iteratedDeriv 2 f x| ≤ C) :
    |f v - f 0| ≤ C * v ^ 2 := by
  have hz := he.deriv_eq
  rw [deriv_comp_neg, neg_zero] at hz
  have h₀ : deriv f 0 = 0 := by linarith
  let S := Icc (-|v|) |v|
  have hs : Convex ℝ S := convex_Icc _ _
  have h0 : 0 ∈ S := abs_le.mp (by simp)
  have hv : v ∈ S := abs_le.mp le_rfl
  have hp (x) (hx : x ∈ S) := hf _ (abs_le.mpr hx)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hp _ h0).2
  have hd (x) (hx : x ∈ S) : DifferentiableAt ℝ (deriv f) x :=
    ((hp x hx).1.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hb (x) (hx : x ∈ S) : ‖deriv (deriv f) x‖ ≤ C := by
    have hh := (hp x hx).2
    rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at hh
    exact hh
  have hu (x) (hx : x ∈ S) : ‖deriv f x‖ ≤ C * |v| := by
    have h := hs.norm_image_sub_le_of_norm_deriv_le hd hb h0 hx
    rw [h₀, sub_zero, sub_zero, Real.norm_eq_abs x] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hC)
  have h := hs.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hp x hx).1.differentiableAt (by norm_num)) hu h0 hv
  simpa only [sub_zero, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs] using h

namespace Layout.Ray

variable {α β γ : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {q : Filter γ} {R : L.Ray g} {w : β → ℝ} {m : ℕ} {r : Fin (n+1)}

lemma Slice.child_jet (S : R.Slice w q) (h : R.Smooth) (hr : L.dep r)
    (hw : Width g w (R.D (L.child r))) (hb : R.Controlled w (L.child r))
    (ht : ∀ i, L.dep i → Jet m q S.time (S.test i) 1 1) :
    LogJet m q S.time (S.path r) (R.F r ∘ S.idx) := by
  have hc := (controls_of_remainder (L.coeff_pos hr) (R.Z_grows _)
    (R.dep_remainder hr (R.grows _).1 (R.grows _).2.1)).2
  have hl : ∀ i, (L.coeff r i : ℂ) ≠ 0 → i ≤ L.child r :=
    fun _ h => L.coeff_le_child (ofReal_ne_zero.mp h)
  have he : S.path r = fun a v =>
      (∑ i, (L.coeff r i : ℂ) * Complex.exp (S.path i a v)) + S.test r a v := by
    funext a v
    rw [S.rule, Layout.rule, ite_eq_left hr]
  rw [he]
  refine LogJet.affine (c := fun i => (L.coeff r i : ℂ)) (X := fun i => R.Z i ∘ S.idx)
    (V := fun i a v => Complex.exp (S.path i a v)) ((R.grows _).1.comp S.tends)
    ?_ (fun i _ => (R.Z_grows i).comp S.tends) ?_ (ht r hr)
  · intro i hi
    have hw' := hw.mono (h.D_bigO (hl i hi))
    have hb' := hb.mono (hl i hi)
    exact S.exp_bound h hw' hb' (S.bounds h i hw' hb' (fun j _ => ht j))
  intro i hi
  rcases (hl i hi).eq_or_lt with rfl | hlt
  · exact hc.comp_tendsto S.tends
  exact ((R.Z_separated hlt).isBigO.trans hc).comp_tendsto S.tends

omit [l.NeBot] in
lemma vertical_path_sample (R : L.Ray g) (w : β → ℝ) (r : Fin (n+1)) (p : β × ℝ) :
    (R.vertical w).path r p = R.P r p.1 := by
  funext v
  unfold Slice.path
  rw [R.vertical_line]
  rfl

lemma Smooth.child_taylor (h : R.Smooth) (hr : L.dep r)
    (hw : Width g w (R.D (L.child r))) (hb : R.Controlled w (L.child r))
    (ht : ∀ i, L.dep i → Jet 2 (slab g w) Prod.snd ((R.vertical w).test i) 1 1)
    (he : ∀ᶠ a in g, (fun v => (R.P r a (-v)).re) =ᶠ[𝓝 0] realPart (R.P r) a) :
    ∀ᶠ p in slab g w, |(sample (R.P r) p).re - R.F r p.1| ≤ R.F r p.1 ^ (9/8:ℝ) * p.2 ^ 2 := by
  have hu := (R.vertical w).child_jet h hr hw hb ht
  have hc := hu.real_upper ((R.grows r).1.comp (R.vertical w).tends) le_rfl
  have hd : ∀ᶠ p in slab g w, ContDiffAt ℝ 2 (realPart (R.P r) p.1) p.2 ∧
      |iteratedDeriv 2 (realPart (R.P r) p.1) p.2| ≤ R.F r p.1 ^ (9/8:ℝ) := by
    filter_upwards [hu.smooth,hc] with p h₁ h₂
    rw [R.vertical_path_sample] at h₁
    change |iteratedDeriv 2 (fun v => ((R.vertical w).path r p v).re) p.2| ≤ _ at h₂
    rw [R.vertical_path_sample] at h₂
    exact ⟨reCLM.contDiff.contDiffAt.comp _ h₁,h₂⟩
  refine slab_iff.mpr ?_
  filter_upwards [he,slab_iff.mp hd] with a ha h₁ v hv
  have hh := even_taylor (f := realPart (R.P r) a) ha (fun x hx => h₁ x (hx.trans hv))
  simpa only [sample,realPart,R.P_center,ofReal_re] using hh

end Layout.Ray

namespace Layout

variable {α : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ}
  (L : Layout f l n) {B M : ℝ} {r : Fin (n+1)} {w : L.Packet B M → ℝ}

lemma forward_taylor (hr : L.dep r) (hw : Width (L.packets B M) w ((L.forward B M).D (L.child r))) :
    ∀ᶠ p in slab (L.packets B M) w, |(sample ((L.forward B M).P r) p).re - (L.forward B M).F r p.1|
      ≤ (L.forward B M).F r p.1 ^ (9/8:ℝ) * p.2 ^ 2 := by
  let R := L.forward B M
  have h := L.forward_smooth B M
  refine h.child_taylor hr hw (L.forward_controlled hw) (fun i hi => ?_) ?_
  · exact (R.vertical w).holo_test (Eventually.of_forall fun p => ⟨p.2.1.2,p.2.2.2⟩)
      (hw.zero (h.D_grows _)) hi 2
  refine Eventually.of_forall fun a => ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : -(1:ℝ)<0) one_pos] with v hv
  have hu : point (R.height a) v ∈ window B := by
    have ht : -B ≤ R.height a := a.2.2.2
    simp only [window,mem_ofPred_eq,point_re,point_im,abs_lt]
    exact ⟨by linarith,hv⟩
  have he := L.path_conj (R.anchor a) (a.2.1.2.symmetric _ hu) r
  change (L.path (R.anchor a) (R.test a) r (point (R.height a) (-v))).re = _
  rw [point_neg]
  exact (congrArg Complex.re he).trans (conj_re _)

end Layout
end Hilbert16.Flags

