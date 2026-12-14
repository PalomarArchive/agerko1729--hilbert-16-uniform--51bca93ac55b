module

public import Hilbert16.Flags.Slice

@[expose] public section

/-! # Propagation of jet bounds through the flag -/

open Filter Asymptotics Function Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags.Layout.Ray

variable {α β γ : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {q : Filter γ} {R : L.Ray g} {w : β → ℝ} {m : ℕ} {i j k : Fin (n+1)}

theorem Smooth.tower_width (h : R.Smooth) (hi : ¬ L.dep i) (h0 : i ≠ 0) (hd : L.dep (prev i))
    (hw : Width g w (R.D i)) : Width g w (R.T (prev i)*R.towerD (prev i)) := by
  let p := prev i
  have hk := (h.rates (L.root p)).logRate
  have ht := headTower_grows (L.depth p-1) (R.Z_grows (L.root p))
  refine hw.mono (IsBigO.of_bound' ?_)
  filter_upwards [ht.eventually_ge_atTop 1, hk.grows.eventually_ge_atTop 0,
    hk.rate_grows.eventually_ge_atTop 0, (R.grows_X hi).eventually_ge_atTop 0, h.eq_rule i]
    with a ht hk hr hx he
  have hd' : 0 ≤ R.towerD p a := mul_nonneg (zero_le_two.trans (towerRate_two_le _ hk)) hr
  change 1 ≤ R.T p a at ht
  have ht0 : 0 ≤ R.T p a := zero_le_one.trans ht
  simp only [rateRule,hi,h0,hd,↓reduceIte] at he
  change R.D i a = 2*R.T p a ^ 2*R.towerD p a+R.X i a at he
  have hh := mul_le_mul_of_nonneg_right (show R.T p a ≤ 2*R.T p a ^ 2 by nlinarith) hd'
  rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg ht0 hd'),he,Real.norm_of_nonneg (by positivity)]
  exact hh.trans (le_add_of_nonneg_right hx)

namespace Slice

variable (S : R.Slice w q) (h : R.Smooth)

structure Bounds (S : R.Slice w q) (m : ℕ) (i : Fin (n+1)) : Prop where
  value : LogJet m q S.time (S.path i) (R.F i ∘ S.idx)
  gaps : ∀ j < i, LogJet m q S.time (S.path i-S.path j) ((R.F i-R.F j) ∘ S.idx)

theorem of_gap (h0 : i ≠ 0) (hp : S.Bounds m (prev i))
    (hg : LogJet m q S.time (S.path i-S.path (prev i)) (R.G i ∘ S.idx)) :
    S.Bounds m i := by
  have ht : Tendsto (R.G i ∘ S.idx) q atTop := ((R.grows i).2.1 _ (prev_lt h0)).comp S.tends
  refine ⟨?_,fun j hj => ?_⟩
  · have he : R.G i ∘ S.idx + R.F (prev i) ∘ S.idx = R.F i ∘ S.idx := by ext; simp [G]
    simpa only [he,sub_add_cancel] using hg.join hp.value ht ((R.grows _).1.comp S.tends)
  rcases (le_prev hj).eq_or_lt with rfl | hlt
  · exact hg
  have he : R.G i ∘ S.idx + (R.F (prev i)-R.F j) ∘ S.idx = (R.F i-R.F j) ∘ S.idx := by
    ext; simp [G]
  simpa only [he,sub_add_sub_cancel] using
    hg.join (hp.gaps j hlt) ht (((R.grows _).2.1 _ hlt).comp S.tends)

theorem slow_bound (hi : ¬ L.dep i) : LogJet m q S.time (S.slow i) (R.X i ∘ S.idx) :=
  (S.slow_jet m i).mono (isBigO_refl _ _)
    ((isLittleO_const_id_atTop (1:ℝ)).comp_tendsto (loss_grows ((R.grows_X hi).comp S.tends))).isBigO

include h

theorem exp_bound (hw : Width g w (R.D i)) (hb : R.Controlled w i) (hi : S.Bounds m i) :
    LogJet m q S.time (fun a v => Complex.exp (S.path i a v)) (R.Z i ∘ S.idx) :=
  (h.angular _ hw hb).value.exp_jet hw (R.grows _).1 S.far hi.value (S.path_time i)

theorem cap_bounds (hc : L.capped i) (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    (hj : S.Bounds m (L.cap i)) :
    LogJet m q S.time (S.path i-S.path (prev i)) (R.G i ∘ S.idx) := by
  obtain ⟨hlt,hi,hp,_⟩ := L.cap_spec hc
  have h0 := ((Fin.zero_le _).trans_lt hlt).ne'
  let j := L.cap i
  have hw' := hw.mono (h.D_bigO hlt.le)
  have hb' := hb.mono hlt.le
  have hz := S.exp_bound h hw' hb' hj
  have heq : loss (R.Z j ∘ S.idx) = square (R.F j ∘ S.idx) := by ext; simp [loss,square,Z]
  have hy : Jet m q S.time (S.fast i) (R.Y i ∘ S.idx) (square (R.F j ∘ S.idx)) := by
    rw [← heq]
    exact hz.const_mul (ofReal_bigO (fun a => L.eta i (R.anchor (S.idx a))) q)
  have hh : R.G i ≤ᶠ[g] R.X i ∧ R.G i ≤ᶠ[g] R.Y i := by
    have hs : ∀ᶠ a in g, R.G i a ≤ min (R.X i a) (R.Y i a) := by
      filter_upwards [(R.grows_X hi).eventually_gt_atTop 0] with a ha
      rw [R.eq_cap hc]
      exact (harmonic_bounds ha (R.Y_positive _ _)).2
    exact ⟨hs.mono fun _ h => h.trans (min_le_left ..),hs.mono fun _ h => h.trans (min_le_right ..)⟩
  have he : R.F 0 ≤ᶠ[g] R.F j := by
    rcases (Fin.zero_le j).eq_or_lt with he | he
    · rw [← he]
    exact (((R.grows j).2.1 _ he).eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h
  have hgap : S.path i-S.path (prev i) = Vertical.parallel (S.slow i) (S.fast i) := by
    funext a v
    simp only [Pi.sub_apply]
    rw [S.rule,Layout.rule,ite_eq_right hi,ite_eq_right h0,ite_eq_right hp,ite_eq_left hc,
      add_sub_cancel_left]
    rfl
  rw [hgap]
  have hg := (R.grows i).2.1 _ (prev_lt h0)
  refine LogJet.cap (S.slow_jet m i) hy (hg.comp S.tends) ((R.grows j).1.comp S.tends)
    (S.tends.eventually hh.1) (S.tends.eventually hh.2) (S.tends.eventually (R.cap_floor he))
    ?_ ?_ ?_ ?_
  · filter_upwards [S.tends.eventually ((R.grows_X hi).eventually_ge_atTop 0)] with a ha
    rw [S.norm_slow,Real.norm_of_nonneg ha]
    exact half_le_self ha
  · filter_upwards [S.far.eventually (h.amplitude hw' hb')] with a ha
    have hp := L.eta_pos i (R.anchor (S.idx a))
    simp only [fast,norm_mul,norm_real,Real.norm_of_nonneg hp.le,path_time,comp_apply,Y,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ha.1 hp.le
  · filter_upwards [S.far.eventually (h.no_poles hw hb)] with a ha
    rw [S.slow_time,S.fast_time]
    exact ha i le_rfl hc
  · have hv := (h.angular i hw hb).gaps _ (prev_lt h0)
    have hd := hv.norm_bounds hg (hw.mono (h.gap_bigO (prev_lt h0))) 1
    rw [← hgap]
    refine IsBigO.of_bound 2 ?_
    filter_upwards [S.far.eventually hd,S.tends.eventually (hg.eventually_ge_atTop 0)] with a ha hh
    simp only [comp_apply,Pi.sub_apply,path_time]
    rw [G,Real.norm_of_nonneg hh]
    exact ha.2.2

theorem tower_bounds (hi : ¬ L.dep i) (h0 : i ≠ 0) (hp : L.dep (prev i))
    (hw : Width g w (R.D i)) (hb : R.Controlled w i) (hv : ∀ j < i, S.Bounds m j) :
    LogJet m q S.time (S.path i-S.path (prev i)) (R.G i ∘ S.idx) := by
  let p := prev i
  let k := L.root p
  have hk : k < i := (L.root_le _).trans_lt (prev_lt h0)
  have hw' := hw.mono (h.D_bigO hk.le)
  have ha := (h.angular _ hw' (hb.mono hk.le)).value
  have ht := ha.tower_jet hw' (R.grows k).1 S.far (hv _ hk).value (S.path_time k) (L.depth p-1)
    (h.tower_width hi h0 hp hw)
  have ht' : Tendsto (R.T p ∘ S.idx) q atTop :=
    (headTower_grows _ (R.Z_grows _)).comp S.tends
  have hga : Tendsto (R.G i ∘ S.idx) q atTop := ((R.grows i).2.1 _ (prev_lt h0)).comp S.tends
  obtain ⟨h1,h2,h3⟩ := R.tower_terms hi h0 hp
  have hu := (ht.square_bound ht').weigh (grows_square ht') hga (h1.comp_tendsto S.tends)
  have hs := (S.slow_bound (m := m) hi).weigh ((R.grows_X hi).comp S.tends) hga (h2.comp_tendsto S.tends)
  have hr := (hv _ (prev_lt h0)).value.weigh ((R.grows _).1.comp S.tends) hga (h3.comp_tendsto S.tends)
  refine ((hu.add hs).sub hr).congr (Eventually.of_forall fun a => Eventually.of_forall fun v => ?_)
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [S.rule,Layout.rule,ite_eq_right hi,ite_eq_right h0,ite_eq_left hp]
  rfl

theorem affine_bound {c : Fin (n+1) → ℝ} {B : VPath γ} {x : β → ℝ}
    (hk : k < i) (hc : ∀ j, c j ≠ 0 → j ≤ k) (hx : Tendsto x g atTop)
    (he : R.Z k =O[g] x) (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    (hv : ∀ j < i, S.Bounds m j) (hd : Jet m q S.time B 1 1) :
    LogJet m q S.time (fun a v => (∑ j, (c j:ℂ)*Complex.exp (S.path j a v)) + B a v)
      (x ∘ S.idx) := by
  have hl : ∀ j, (c j : ℂ) ≠ 0 → j ≤ k := fun j hj => hc j (ofReal_ne_zero.mp hj)
  refine LogJet.affine (c := fun j => (c j:ℂ)) (X := fun j => R.Z j ∘ S.idx)
    (V := fun j a v => Complex.exp (S.path j a v)) (hx.comp S.tends)
    ?_ (fun j _ => (R.Z_grows j).comp S.tends) ?_ hd
  · intro j hj
    have hh := (hl _ hj).trans_lt hk
    exact S.exp_bound h (hw.mono (h.D_bigO hh.le)) (hb.mono hh.le) (hv _ hh)
  intro j hj
  rcases (hl j hj).eq_or_lt with rfl | hlt
  · exact he.comp_tendsto S.tends
  exact ((R.Z_separated hlt).isBigO.trans he).comp_tendsto S.tends

theorem dependent_bounds (hi : L.dep i) (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    (hv : ∀ j < i, S.Bounds m j) (ht : ∀ j ≤ i, L.dep j → Jet m q S.time (S.test j) 1 1) :
    LogJet m q S.time (S.path i-S.path (prev i)) (R.G i ∘ S.idx) := by
  have hp := prev_lt ((Fin.zero_le _).trans_lt (L.child_lt hi)).ne'
  have hg : Tendsto (R.G i) g atTop := (R.grows i).2.1 _ hp
  by_cases hj : L.dep (prev i)
  · obtain ⟨k,hk,hc,he⟩ := L.positive_difference hi hj hp
    let c := fun j => L.coeff i j - L.coeff (prev i) j
    have htop : ∀ j, c j ≠ 0 → j ≤ k :=
      fun _ h => le_of_not_gt fun hh => h (sub_eq_zero.mpr (he _ hh).symm)
    have hs := (controls_of_remainder (sub_pos.mpr hc) (R.Z_grows k)
      (R.dep_difference hi hj he (R.grows _).1 (R.grows _).2.1)).2
    have hh := S.affine_bound h hk htop hg hs hw hb hv ((ht _ le_rfl hi).sub (ht _ hp.le hj))
    refine hh.congr (Eventually.of_forall fun a => Eventually.of_forall fun v => ?_)
    simp only [Pi.sub_apply,c,ofReal_sub,sub_mul,Finset.sum_sub_distrib]
    rw [S.rule i,S.rule (prev i),Layout.rule,Layout.rule,ite_eq_left hi,ite_eq_left hj]
    abel
  have hk := L.child_lt hi
  have hs := R.below_last_dependent hi hj (R.grows _).1
  have hd : (R.G i - L.coeff i (L.child i) • R.Z (L.child i)) =o[g] R.Z (L.child i) := by
    rw [G,sub_right_comm]
    exact (R.dep_remainder hi (R.grows _).1 (R.grows _).2.1).sub hs
  have hz := (controls_of_remainder (L.coeff_pos hi) (R.Z_grows _) hd).2
  have hh := S.affine_bound h hk (fun _ => L.coeff_le_child) hg hz hw hb hv (ht _ le_rfl hi)
  have he := (hv _ hp).value.weigh ((R.grows _).1.comp S.tends) (hg.comp S.tends)
    ((hs.isBigO.trans hz).comp_tendsto S.tends)
  refine (hh.sub he).congr (Eventually.of_forall fun a => Eventually.of_forall fun v => ?_)
  simp only [Pi.sub_apply]
  rw [S.rule i,Layout.rule,ite_eq_left hi]

/-- The logarithms and every gap have order-`k` jets bounded
by the real value times the `2k`-th power of its logarithm. -/
theorem bounds (i : Fin (n+1)) (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    (ht : ∀ j ≤ i, L.dep j → Jet m q S.time (S.test j) 1 1) : S.Bounds m i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hv : ∀ j < i, S.Bounds m j :=
      fun j hj => ih j hj (hw.mono (h.D_bigO hj.le)) (hb.mono hj.le)
        (fun k hk => ht k (hk.trans hj.le))
    by_cases h0 : i = 0
    · subst i
      refine ⟨?_,fun _ h => (h.not_ge (Fin.zero_le _)).elim⟩
      rw [R.eq_zero]
      refine (S.slow_bound L.zero_free).congr (Eventually.of_forall fun a => Eventually.of_forall fun v => ?_)
      rw [S.rule,Layout.rule,ite_eq_right L.zero_free,ite_eq_left rfl]
      rfl
    refine S.of_gap h0 (hv _ (prev_lt h0)) ?_
    by_cases hi : L.dep i
    · exact S.dependent_bounds h hi hw hb hv ht
    by_cases hp : L.dep (prev i)
    · exact S.tower_bounds h hi h0 hp hw hb hv
    by_cases hc : L.capped i
    · exact S.cap_bounds h hc hw hb (hv _ (L.cap_spec hc).1)
    rw [R.eq_slow hi h0 hp hc]
    refine (S.slow_bound hi).congr (Eventually.of_forall fun a => Eventually.of_forall fun v => ?_)
    simp only [Pi.sub_apply]
    rw [S.rule,Layout.rule,ite_eq_right hi,ite_eq_right h0,ite_eq_right hp,ite_eq_right hc,
      add_sub_cancel_left]
    rfl

end Slice
end Hilbert16.Flags.Layout.Ray
