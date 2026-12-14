module

public import Hilbert16.Flags.TaperCover
public import Hilbert16.Flags.RecedingArc
public import Hilbert16.Flags.Zone.ArcDiscs

@[expose] public section

/-! The switching regions of the provisional arc sit
inside the active regions of the implicit solutions. -/

noncomputable section
open Function Set Filter Topology Metric Complex Asymptotics
open scoped ComplexConjugate

namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p ε : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {J K : Set (ι → ℂ)}

lemma Tested.taper_nesting [m.NeBot] (S : P.Tested bg J K 0 A U p) (he : ε ∈ Ioc (0:ℝ) (1/5)) :
    ∀ᶠ x in m,(∀ i,L.TaperAt (P.anchor x) (P.background x) i ε B (P.place x)) →
      L.Tapers (P.anchor x) (P.background x) ε A B p (P.place x) := by
  let T := S.family
  have he' : ε/4 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [he.1],by linarith [he.2]⟩
  have he'' : 5*ε ∈ Ioc (0:ℝ) 1 := ⟨by linarith [he.1],by linarith [he.2]⟩
  have ht := eventually_all.mpr fun i => T.every.mp ((T.here _ _).filter_mono (T.core_zone i 0 he'))
  filter_upwards [S.same,S.stage,P.lower,ht] with x hx hl hp ht h
  let D := T.D x
  let u := P.place x
  have hu := (T.back _ _).le.trans hl
  have hc (i) {t : ℝ} (het : t ∈ Ioc (0:ℝ) 1) : u ∈ D.core i t ↔ u ∈ L.targetCore (P.anchor x) (P.background x) B i t := by
    rw [hx.2.1.core D hu i het,hx.1]
    exact ⟨fun h => ⟨⟨hp,h.1.2⟩,h.2⟩,fun h => ⟨⟨hu,h.1.2⟩,h.2⟩⟩
  have hz (i) : u ∈ D.zone i ↔ u ∈ L.targetZone (P.anchor x) (P.background x) A B p i := by
    rw [hx.2.1.zone D hu i,hx.1]
    exact ⟨fun h => ⟨⟨hp,h.1.2⟩,h.2⟩,fun h => ⟨⟨hu,h.1.2⟩,h.2⟩⟩
  refine ⟨h,fun i hi => (hz i).mp (ht i u ((hc i he').mpr hi) hl).1,fun i j hij hi => ?_⟩
  exact (hc i he'').mp (D.core_antitone ⟨one_pos,le_rfl⟩ he'' he''.2
    (D.core_nested hij (D.zone_sector j ((hz j).mpr hi))))

end Hilbert16.Flags.Layout.TargetFamily

namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

variable {P bg w F φ} {v : β → ℝ} {d : ℕ}
  {c : ℝ} [l.NeBot] {W₀ : Filter (Point n (ι → ℂ))}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hv : Tendsto v m (𝓝 0))
local notation "H" => P.equation bg w F φ



variable (hb : P.Around φ) {A M p ε : ℝ} (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p)
  (hd : 0 < d) (he : ε ∈ Ioc (0:ℝ) (1/5))
local notation "ψ" => P.provision bg w F φ d
local notation "X" => P.scene bg ψ v
local notation "b" => TargetFamily.background X
local notation "z" => P.atHeight v
include hg hs hp hi ha hb hv hd he

lemma Data.taper_at_seed (i : Fin (n+1)) : ∀ᶠ x in m,L.TaperAt (P.a x) (b x) i ε B (z x) := by
  obtain ⟨⟨Q,C,hr,hQ⟩,hX⟩ := ha.regionsAt hg hs hp hi hb hv d hd
  obtain ⟨S⟩ := hQ.attains hr hg hs univ_mem
  obtain ⟨M,hM⟩ := S.control B
  obtain ⟨R,_,hR⟩ := L.forward_estimate B M 2 1 (le_refl i)
  have hψ := ha.provision_recedes hg hs hp hi hv hb 1 d
  have h₀ := near_background hg hψ.value
  have ht := P.far.eventually (L.holomorphic_strip B M 2 i)
  filter_upwards [P.far.eventually (hR (1/8) (by norm_num)),(X).lower,hX,S.rates,S.matchAt,hM,
    (S.grows i).eventually_ge_atTop 4,h₀,ht] with x hx hl hh hr hS hm h₁ h₀ ht
  refine taper_at hl ⟨he.1,by linarith [he.2]⟩ h₁ (by rw [show (z x).re = _ from point_re _ _];exact hh.2 i) fun hw => ?_
  have hs' : L.rate (P.a x) (S.test x) i ((X).place x).re = (X).speed i x := hr i
  have hh' : (X).place x ∈ L.angularStrip (P.a x) (S.test x) i B 2 :=
    ⟨hl,by change _ ≤ 2/L.rate (P.a x) (S.test x) i ((X).place x).re; rw [hs',le_div_iff₀ (show 0 < (X).speed i x by linarith)];exact hw⟩
  have hi := (hx _ hm _ hh').phase_error
  rw [hS.1.path,hs'] at hi
  refine ⟨?_,hi.trans ((mul_le_mul_of_nonneg_left hw (by norm_num)).trans_eq (by norm_num))⟩
  change ContinuousAt (L.path (P.a x) (fun i => bg i ∘ ψ x) i) (z x)
  rw [joint_path_comp]
  have hA := (ht _ hm _ hl _ hh'.2).2.2
  rw [point_re_im] at hA
  have hj := L.jointPath_analytic (i:=i) (fun k _ => h₀ k) (fun k hk _ => hA k hk)
  exact hj.continuousAt.comp_of_eq (continuousAt_id.prodMk hh.1) rfl

include hM hA h₂ in
theorem Data.tapers : ∀ᶠ x in m,L.Tapers (P.a x) (b x) ε A B p (z x) := by
  rcases m.eq_or_neBot with hm|hm
  · simp [hm]
  obtain ⟨⟨Q,C,hr,hQ⟩,_⟩ := ha.regionsAt hg hs hp hi hb hv d hd
  obtain ⟨_,T,_⟩ := hQ.fixedTest hr hg hs hM hA univ_mem 0 h₂
  filter_upwards [T.taper_nesting he,eventually_all.mpr (ha.taper_at_seed hg hs hp hi hv hb hd he)] with x hx hg
  exact hx hg

end Hilbert16.Flags.Layout.ArcCenters


