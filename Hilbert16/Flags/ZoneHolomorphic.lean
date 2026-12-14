module

public import Hilbert16.Flags.ZoneEntry

@[expose] public section

/-! Holomorphic continuation of the actual branch on
all receding complex arcs up to a whole buffered side. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

variable {P bg w F φ} {v : β → ℝ} {c A p : ℝ} {d : ℕ} [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.WidePivot y bg (lift w) F c A) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (h₂ : 2 ≤ p) (hd : p+5 ≤ (d:ℝ)) (hc : P.Zoned bg w F φ v A p d)
local notation "S" => P.provision bg w F φ d
local notation "X" => P.scene bg S v
local notation "H" => P.equation bg w F φ

local notation "W" => P.scene bg (P.landingAt bg w F φ d) v
include hg hs hp hi ha hb hv h₂ hd hc

theorem Data.open_side :
    ∀ᶠ x in m,L.Tight (P.a x) ((X).background x) (Fin.last n) (P.atHeight v x) ∧
      L.targetZone (P.a x) ((X).background x) A (B+1) (p+1) (Fin.last n) ∈ 𝓝 (P.atHeight v x) := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  obtain ⟨⟨Q,C,hr,hQ⟩,ht⟩ := ha.regionsAt hg hs hp.profile hi hb hv d hd'
  have hz := TargetFamily.BufferedZone.mk hQ hr h₂ hc P.far
  have hu := hz.tight hg hs hp.pos (lt_add_one p) (by linarith)
  filter_upwards [ht,hu,near_background hg (hr.target_limit.congr' hQ.target)] with x ht hu hj
  have h₀ : (P.atHeight v x).re = P.u x := point_re _ _
  refine ⟨hu.1,neighbor_zone hu.2.2 ?_ ?_ hu.2.1⟩
  · rw [h₀];exact ht.2 _
  intro j hj'
  change ContinuousAt (L.path (P.a x) (fun j => bg j ∘ S x) _) _
  rw [joint_path_comp]
  have he := L.jointPath_analytic (i := j) (fun k _ => hj k) (fun k hk => hu.1.2.2 _ (hk.trans hj'))
  exact he.continuousAt.comp_of_eq (continuousAt_id.prodMk ht.1) rfl

theorem Data.safe_side :
    ∀ᶠ x in m,∀ᶠ s in 𝓝 (P.atHeight v x),SafeAt (H x) d s := by
  let G := ha.nearby.reindex (P.re_hover v)
  let ψ := φ ∘ (Prod.fst : β × ℂ → β)
  let t := im ∘ (Prod.snd : β × ℂ → ℂ)
  have hψ : G.Data ψ := ha.localizes.reindex (P.re_hover v)
  have hψ' : G.Around ψ := (hb.localizes ha).reindex (P.re_hover v)
  have ht : Tendsto t (hover m (P.atHeight v)) (𝓝 0) := by
    refine hover.nearby (g := fun _ => im) (.of_forall fun _ => continuous_im.continuousAt) ?_
    exact hv.congr' (.of_forall fun _ => (point_im _ _).symm)
  have hpoint (p : β × ℂ) : G.atHeight t p = p.2 := point_re_im _
  have hh := ha.open_side hg hs hp hi hb hv h₂ hd hc
  have hr : G.Zoned bg w F ψ t A (p+1) d := by
    refine hover.every.mpr ?_
    filter_upwards [hh] with x hx
    filter_upwards [hx.2] with s hs
    rw [hpoint]
    exact hs
  have hu := (hψ.admitted hg hs hp hψ' ht (by linarith) (by linarith) hr hi).safe
  filter_upwards [hover.every.mp hu] with x hx
  filter_upwards [hx] with s hs
  rw [hpoint] at hs
  exact hs

theorem Data.side_holomorphic :
    ∀ᶠ x in m,AnalyticAt ℂ (BandRoot.solveAt (H x) d) (P.atHeight v x) ∧
      AnalyticAt ℂ (P.landingAt bg w F φ d x) (P.atHeight v x) ∧
        ∀ᶠ z in 𝓝 (P.atHeight v x),H x (z,BandRoot.solveAt (H x) d z) = 0 := by
  obtain ⟨g,h⟩ := ha.branch hg hs hp.profile hi
  have ht := ha.open_side hg hs hp hi hb hv h₂ hd hc
  have hs' := ha.admitted hg hs hp hb hv h₂ (by linarith) hc hi
  have hu := hs'.visits
  obtain ⟨Q,C,hQ⟩ := hs'.jets 1 one_pos
  have hh := near_background hg (hQ.recedes.target_limit.congr' hQ.jets.target)
  filter_upwards [ha.safe_side hg hs hp hi hb hv h₂ hd hc,ht,hu.eventually hp.profile.analytic,(hp.profile.speed.comp hu).eventually_ne hp.profile.unit,
    hh,hQ.jets.reach,Corrects.agrees hg hs hp.profile ha h,hb.regular hv] with x hq ht hf hd hg he hG hx
  let z := P.atHeight v x
  let r := BandRoot.solveAt (H x) d z
  let J := fun t : ℂ × ℂ => (t.1,φ x t.1 + t.2 • lift w)
  have hj : AnalyticAt ℂ J (z,r) := analyticAt_fst.prod ((hx.comp_of_eq analyticAt_fst rfl).add (analyticAt_snd.smul analyticAt_const))
  have hpoint : L.jointPoint bg (P.a x) (J (z,r)) = (W).point x := he.point.symm
  have hd' : AnalyticAt ℂ (H x) (z,r) := by
    have hb : AnalyticAt ℂ (L.jointPoint bg (P.a x)) (J (z,r)) :=
      L.jointPoint_analytic bg hg (fun j => ht.1.2.2 j (Fin.le_last j))
    exact hf.comp_of_eq (hb.comp hj) hpoint
  let t := L.jointPoint bg (P.a x) (z,φ x z)
  have ht' (s : ℂ) : L.trialPoint bg (lift w) t s = L.jointPoint bg (P.a x) (J (z,s)) := L.joint_trial bg (lift w) _ _ _ s
  have he : (fun s => H x (z,s)) = L.trialField bg (lift w) F t := funext fun s => congrArg F (ht' s).symm
  have hh : deriv (fun s => H x (z,s)) r ≠ 0 := by
    have hg' := L.trial_deriv bg (lift w) (F := F) (w := t) (t := r)
      (by rw [ht',hpoint];exact hg) (by rw [ht',hpoint];exact hf)
    rw [he,hg'.deriv,ht',hpoint];exact hd
  have hu : z.re = P.u x := point_re _ _
  have hg := (hu.symm ▸ hG).holomorphicAt d hd' hh hq
  exact ⟨hg,hx.add (hg.smul analyticAt_const),hq.mono fun _ h => h.2.1⟩

end Hilbert16.Flags.Layout.ArcCenters
