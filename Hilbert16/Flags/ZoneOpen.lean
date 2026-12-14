module

public import Hilbert16.Flags.ZoneSolve

@[expose] public section

/-! Holomorphic free coordinates and strict side margins at
independently prescribed places give nearby zones. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B A p q : ℝ} {a : α} {i : Fin (n+1)} {b : Fin (n+1) → ℂ → ℂ}
  {z : ℂ}

lemma side_continuousAt (ha : ∀ j ≤ i,ContinuousAt (L.path a b j) z) (hp : 0 < (L.path a b i z).re) :
    ContinuousAt (L.sideFn a b i A p) z := by
  have hi := ha i le_rfl
  exact (hi.cexp.sub (continuousAt_const.mul (tendsto_finsetSum _
    (fun j hj => (ha j (Finset.mem_Iio.mp hj).le).cexp)))).sub ((correction_analytic hp p).continuousAt.comp hi)

lemma neighbor_zone (h : z ∈ L.strictZone a b A B p i)
    (hr : ContinuousAt (L.rate a b i) z.re) (ha : ∀ j ≤ i,ContinuousAt (L.path a b j) z)
    (hp : 0 < (L.path a b i z).re) :
    L.targetZone a b A (B+1) p i ∈ 𝓝 z := by
  have hv := continuous_im.continuousAt.abs.mul (hr.comp continuous_re.continuousAt)
  have hi := (continuous_im.continuousAt.comp (ha i le_rfl)).abs
  have hs := continuous_re.continuousAt.comp (side_continuousAt (A := A) (p := p) ha hp)
  have hu : -(B+1) < z.re := by linarith [h.1.1.1]
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hu),
    hv.eventually (gt_mem_nhds h.2.2.2),hi.eventually (gt_mem_nhds h.2.1),hs.eventually (lt_mem_nhds h.2.2.1)]
    with w hu hv hi hs
  exact ⟨⟨hu.le,hv.le,hi.le⟩,hs.le⟩

namespace TargetFamily
variable [l.NeBot] {C : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d}
  (h : P.BufferedZone A y bg Q C p)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include h hg hs

theorem BufferedZone.tight (hA : 0 ≤ A) (hq : p < q) (hd : p ≤ (d:ℝ)) :
    ∀ᶠ x in m,L.Tight (P.anchor x) (P.background x) (Fin.last n) (P.place x) ∧
      0 < (P.path (Fin.last n) x).re ∧ P.place x ∈ L.strictZone (P.anchor x) (P.background x) A B q (Fin.last n) := by
  obtain ⟨U⟩ := h.jets.attains h.recedes hg hs univ_mem
  obtain ⟨M,hm⟩ := U.control B
  let i := Fin.last n
  have hh := U.zone_bounds hA h.order hq hd h.zone
  have hj : (P.ord-P.ord) =O[m] (fun x => |(P.place x).im|^(d+3)) := by
    rw [sub_self];exact Asymptotics.isBigO_zero _ _
  have he := h.jets.compare_zone (U := P) h.recedes hg hs rfl rfl h.jets.reach d hj hA h.order hq hd h.zone
  filter_upwards [he,hh.large,hm,U.rates,P.front_strip M 2 i,
    (hh.forward.grows i).eventually_gt_atTop 0] with x he hh hm hr ha hu
  refine ⟨⟨he.2.2.2,he.2.1,fun j hj hf => ?_⟩,lt_of_lt_of_le (by norm_num) hh,he⟩
  have hs : |(P.place x).im| ≤ 2/L.rate (P.anchor x) (U.test x) i (P.place x).re := by
    rw [hr,le_div_iff₀ hu];exact he.2.2.2.le
  have hh := (ha _ hm he.1.1.1 _ hs).2.2 _ hj
  have he : L.path (P.anchor x) (U.test x) j = L.path (P.anchor x) (fun _ _ => 0) j :=
    funext fun z => L.free_path_independent _ _ _ z hf
  rwa [point_re_im,he] at hh

end TargetFamily
end Hilbert16.Flags.Layout
