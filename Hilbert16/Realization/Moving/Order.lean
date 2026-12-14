module

public import Hilbert16.Realization.Moving.Family

@[expose] public section

/-! Moving sectors, contours, and buffered sides. All comparisons
hold uniformly to the right of the original common starting point. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

open Defects

lemma order_margin (hj : j < i) (he : 0 < ε) (hd : 0 < δ) (k) :
    ∀ᶠ x in T.points k (T.sector i), ε ≤ (T.D x.1).margin i x.2 →
      (T.Z j x).re ≤ δ * (T.Z i x).re := by
  have h := (T.gap_large hj k (T.sector i)).eventually (poly_exp (32*(1+1/ε)/δ) 2 one_pos)
  filter_upwards [T.here _ _,h] with x hx h hm
  exact (T.D x.1).order_cost_of hj he hd hx.1 hm h

lemma core_sector (i k) (he : ε ∈ Ioc (0:ℝ) 1) : T.points k (T.core i ε) ≤ T.points k (T.sector i) :=
  T.points_le le_rfl ((T.here _ _).mono fun x h => (T.D x.1).core_sector _ he h.1)

lemma core_order (hj : j < i) (he : ε ∈ Ioc (0:ℝ) 1) (hd : 0 < δ) (k) :
    ∀ᶠ x in T.points k (T.core i ε), (T.Z j x).re ≤ δ * (T.Z i x).re := by
  filter_upwards [(T.order_margin hj he.1 hd k).filter_mono (T.core_sector i k he),T.here _ _]
    with x h hx using h (((T.D x.1).core_iff he).mp hx.1).2

lemma collar_core (i k) (he : ε ∈ Ioc (0:ℝ) 1) :
    T.points k (T.collar i ε) ≤ T.points k (T.core i (ε/2)) := by
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _] with x hx
  exact ((T.D x.1).core_iff ⟨half_pos he.1,by linarith [he.2]⟩).mpr
    ⟨⟨(T.back _ _).le.trans hx.2,hx.1.1,hx.1.2.1⟩,le_trans (by linarith [he.1]) hx.1.2.2.1⟩

lemma collar_size (i k ε) : ∀ᶠ x in T.points k (T.collar i ε),
    0 ≤ T.V i x ∧ ε/3 * T.V i x ≤ (T.Z i x).re ∧ (T.Z i x).re ≤ 3*ε * T.V i x := by
  filter_upwards [T.here _ _] with x hx
  have hu := (T.back _ _).le.trans hx.2
  have hh := ((T.D x.1).strip i x.2 ⟨hu,hx.1.1,hx.1.2.1⟩).amplitude
  exact collar_estimate ((T.D x.1).rate_pos i hu) hx.1 hh.1 hh.2

def collars (i : Fin (n+1)) (k : ℕ) : Expansion.Collars (β × ℂ) :=
  ⟨T.V i,T.Z i,fun ε => T.points k (T.collar i ε),Eventually.of_forall (T.collar_size i k)⟩

variable [m.NeBot]

lemma side_lower (i k) (he : 0 < ε) :
    ∀ᶠ x in T.points k (T.sector i), ε ≤ (T.D x.1).margin i x.2 → ∀ e ≥ (2:ℝ),
      (T.Z i x).re / 2 ≤ (L.sideFn (T.a x.1) (T.b x.1) i A e x.2).re := by
  obtain ⟨x,_⟩ := (eventually_true (f := m)).exists
  let s := Finset.Iio i
  let δ := 1 / (4 * A * (s.card + 1))
  have ha := (T.D x).fixed.pos.trans_le (T.D x).leading
  have hd : 0 < δ := by unfold δ; positivity
  have ht : ∀ᶠ x in T.points k (T.sector i), ∀ j ∈ s, ε ≤ (T.D x.1).margin i x.2 →
      (T.Z j x).re ≤ δ * (T.Z i x).re :=
    (eventually_all_finset s).mpr fun j hj => T.order_margin (Finset.mem_Iio.mp hj) he hd k
  have hc := (T.val_large i k (T.sector i)).eventually
    (rpow_major (4/(ε*(1/4))) (by norm_num : (9/8:ℝ)<2))
  filter_upwards [ht,hc,T.here _ _] with x ht hc hx hm e hE
  exact (T.D x.1).side_lower_of hx.1 e (fun j hj => ht j hj hm)
    ((T.D x.1).correction_cost_of i he (by norm_num) hx.1 hm e hE hc)

lemma core_zone (i k) (he : ε ∈ Ioc (0:ℝ) 1) : T.points k (T.core i ε) ≤ T.points k (T.zone i) := by
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _,(T.side_lower i k he.1).filter_mono (T.core_sector i k he)] with x hx h
  let D := T.D x.1
  obtain ⟨hz,hm⟩ := (D.core_iff he).mp hx.1
  exact D.zone_of hz ((div_nonneg (D.nonneg hz) two_pos.le).trans (h hm p D.exponent.1))

lemma nested_sector (hj : j < i) (k) : T.points k (T.sector i) ≤ T.points k (T.zone j) :=
  (T.points_le le_rfl ((T.here _ _).mono fun x h => (T.D x.1).core_nested hj h.1)).trans
    (T.core_zone j k ⟨one_pos,le_rfl⟩)

lemma nested (hj : j < i) (k) (he : ε ∈ Ioc (0:ℝ) 1) :
    T.points k (T.core i ε) ≤ T.points k (T.zone j) :=
  (T.core_sector i k he).trans (T.nested_sector hj k)

lemma collar_rim (hi : i ≠ 0) (k) (he : ε ∈ Ioc (0:ℝ) (1/4)) :
    T.points k (T.collar i ε) ≤ T.points k (T.rim i) := by
  have h := (T.collar_core i k (TestPath.full he)).trans
    (T.nested (prev_lt hi) k ⟨half_pos he.1,by linarith [he.2]⟩)
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _,(T.here _ _).filter_mono h] with x hx h
  exact ⟨h.1,(T.D x.1).collar_outside le_rfl ⟨one_pos,le_rfl⟩ (by linarith [he.2]) hx.1⟩

lemma adjusted (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) 1) (R : ℝ) :
    ∀ᶠ x in m, L.Along (T.a x) (T.b x) T.M A (-T.stage 0 x) 2 U ε T.N i R := by
  filter_upwards [(T.large (prev i)).eventually_ge_atTop R,
    (T.gaps i (prev i) (prev_lt hi)).eventually_ge_atTop R,
    eventually_all.mpr (fun j => T.every.mp (T.side_lower j 0 he.1))] with x hf hg h
  rw [← (T.common x).1,← (T.common x).2]
  let D := T.D x
  let H := D.along i hi
  have hv (v : ℝ) (h : - -T.stage 0 x ≤ v) : -B ≤ v := by linarith [T.back 0 x]
  refine ⟨?_,fun u hu => H.floor u (hv _ hu),?_,
    fun r hr u hu => H.dep r hr u (hv _ hu),?_⟩
  · exact ⟨convex_Ici _,hi,H.track.fixed,fun j u hu => D.rates j u (hv _ hu),
      fun j k hk u hu => D.gaps j k hk u (hv _ hu),fun u hu => H.track.adjacent _ (hv _ hu)⟩
  · intro u hu
    have h' := (T.stage_start 0 x).trans (neg_neg (T.stage 0 x) ▸ hu)
    exact ⟨hf.trans ((D.logRate _).mono (convex_Ici _) (T.start x).le (hv _ hu) h'),
      hg.trans ((D.gapRate (prev_lt hi)).mono (convex_Ici _) (T.start x).le (hv _ hu) h')⟩
  intro j z hz
  have hz' : z ∈ D.sector j := ⟨hv _ hz.1,hz.2⟩
  let K := D.strip j z hz'
  refine { K with nest := ?_, lower := ?_ }
  · intro k hk
    exact (max_le_max_left _ he.2).trans (K.nest k hk)
  exact fun e hE hη => h j z hz' (neg_neg (T.stage 0 x) ▸ hz.1) hη e hE.1

end Hilbert16.Flags.Layout.Moving
