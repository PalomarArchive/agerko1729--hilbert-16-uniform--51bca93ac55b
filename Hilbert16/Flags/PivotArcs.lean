module

public import Hilbert16.Flags.ArcCenters

@[expose] public section

/-! On a real implicit arc all positive jet orders of
the solved coordinate vanish in the limiting filter. -/

noncomputable section
open Function Filter Set Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℂ) (F : Point n (ι → ℂ) → ℂ)

structure RootArc where
  path : β → ℂ → ι → ℂ
  jets : ℕ → β → ι → ℝ
  ordinary : ℕ → β → ι → ℝ
  solved : ℕ → β → ℂ
  regular : ∀ᶠ x in m,AnalyticAt ℂ (path x) (P.u x:ℂ)
  value : ∀ᶠ x in m,path x (P.u x:ℂ) = lift (P.val x)
  equation : ∀ᶠ x in m,L.onPath bg F (P.a x) (path x) =ᶠ[𝓝 (P.u x:ℂ)] 0
  deriv : ∀ j,0 < j → ∀ᶠ x in m,iteratedDeriv j (path x) (P.u x:ℂ) = lift (jets j x)
  split : ∀ j,0 < j → ∀ᶠ x in m,lift (jets j x) = lift (ordinary j x)+solved j x • w
  slow : ∀ j,0 < j → Tendsto (ordinary j) m (𝓝 0)

variable {P bg w F} {c : ℂ} [l.NeBot] (R : P.RootArc bg w F)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀)
include hg hs hp

theorem RootArc.limits (k : ℕ) (hk : 0 < k) :
    Tendsto (R.solved k) m (𝓝 0) ∧ Tendsto (R.jets k) m (𝓝 0) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let q := fun j => if j < k then R.jets j else R.ordinary j
    have hq (j : ℕ) (hj : 0 < j) : Tendsto (q j) m (𝓝 0) := by
      unfold q
      split
      · rename_i hu
        exact (ih _ hu hj).2
      exact R.slow _ hj
    let H := fun x => (P.sample q k x).path y 1 0
    have he := P.negligible q k hg hs hk hq hp k
    have hf := hp.speed.comp (P.test hg hs hp)
    have hv := he.neg.div hf hp.unit
    rw [neg_zero,zero_div] at hv
    have hb : ∀ᶠ x in m,∀ j < k,iteratedDeriv j (R.path x) (P.u x:ℂ) = iteratedDeriv j (H x) (P.u x:ℂ) := by
      have hh : ∀ᶠ x in m,∀ j : Fin k,iteratedDeriv j.val (R.path x) (P.u x:ℂ) = iteratedDeriv j.val (H x) (P.u x:ℂ) := by
        refine eventually_all.mpr fun j => ?_
        rcases j with ⟨j,hj⟩
        by_cases hu : j=0
        · subst j
          filter_upwards [R.value] with x hx
          simp only [iteratedDeriv_zero,hx]
          exact ((P.sample q k x).first y 1).symm
        filter_upwards [R.deriv j (by omega)] with x hx
        rw [hx,show H x = (P.sample q k x).path y 1 0 from rfl,P.iterated_sample _ _ _ _ (by omega) hj.le]
        simp [q,hj]
      exact hh.mono fun _ hh j hj => hh ⟨j,hj⟩
    have hroot : Tendsto (R.solved k) m (𝓝 0) := by
      refine hv.congr' ?_
      filter_upwards [P.regular hg hs hp,R.regular,R.equation,R.deriv k hk,R.split k hk,hb,
        hf.eventually_ne hp.unit] with x hr ha he hj hs hb hn
      have hc : (↑(P.u x),H x (P.u x:ℂ)) = P.base x := Prod.ext rfl ((P.sample q k x).first y 1)
      have ht := arc_contact ha ((P.sample q k x).analytic y 1 0 _) (hc.symm ▸ hr.1) hk hb
      change iteratedDeriv k (L.onPath bg F (P.a x) (R.path x)) _ -
        iteratedDeriv k (L.onPath bg F (P.a x) (H x)) _ =
        fderiv ℂ (P.field bg F x) ((P.u x:ℂ),H x _) (0,iteratedDeriv k (R.path x) _-iteratedDeriv k (H x) _) at ht
      have hq : iteratedDeriv k (H x) (P.u x:ℂ) = lift (R.ordinary k x) := by
        rw [show H x = (P.sample q k x).path y 1 0 from rfl,P.iterated_sample _ _ _ _ hk le_rfl]
        simp [q]
      have hz : iteratedDeriv k (L.onPath bg F (P.a x) (R.path x)) (P.u x:ℂ) = 0 := by
        rw [he.iteratedDeriv_eq];simp
      have hu : ((0:ℂ),R.solved k x • w) = R.solved k x • ((0:ℂ),w) := Prod.ext (by simp) rfl
      rw [hc,hj,hq,hs,add_sub_cancel_left,hu,map_smul,hr.2,hz,zero_sub] at ht
      exact (div_eq_iff hn).mpr ht
    refine ⟨hroot,?_⟩
    have he := (((analytic_lift (0:ι → ℝ)).continuousAt.tendsto.comp (R.slow k hk)).add
      (hroot.smul_const w)).congr' ((R.split k hk).mono fun _ h => h.symm)
    refine tendsto_pi_nhds.mpr fun j => ?_
    have ht := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_pi_nhds.mp he j)
    simpa only [comp_def,Complexify.lift,Pi.zero_apply,zero_smul,add_zero,Complex.ofReal_re] using ht

end Hilbert16.Flags.Layout.ArcCenters


