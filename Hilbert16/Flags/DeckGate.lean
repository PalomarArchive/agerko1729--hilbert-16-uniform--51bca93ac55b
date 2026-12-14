module

public import Hilbert16.Flags.Deck
public import Hilbert16.Flags.TaperSeed

@[expose] public section

/-! The provisional gates are nested and locally regular
for every common seed. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B
variable [l.NeBot] {M:ℝ}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (h : D.Draft bg B y d) (u : D.Rows bg B A p d)
  (h' : D.Draft bg (B+1) y d) (u' : D.Rows bg (B+1) A (p+1) d)
  (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) (hd : p+4 ≤ (d:ℝ)) (hk : p ≤ (k:ℝ))
local notation "X" => D.sample bg B
local notation "Y" => D.sample bg (B+1)
local notation "b" => TargetFamily.background X
local notation "a" => TargetFamily.anchor X
local notation "z" => TargetFamily.place X
local notation "σ" => (D.row (Fin.last n))
local notation "χ" => D.gates bg ε
local notation "e" => D.active bg B i A p
local notation "F" => (fun x : β × ℂ => D.seed (Prod.fst x))

include hg h u in
lemma Draft.regions : ∀ᶠ x in Ω,ContinuousAt (D.seed x.1) (z x) ∧ ∀ i,ContinuousAt (L.rate (a x) (b x) i) x.2.re := by
  have hq : Tendsto (fun x => σ x.1 x.2.re) Ω (𝓝 (lift y)) :=
    (h.jets.value.comp late.axis).congr' (u.axis.mono fun _ hu => hu.2.eq_of_nhds.symm)
  have h₀ : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  filter_upwards [h.jets.smooth,u.axis,ArcCenters.near_background hg hq,(show Tendsto (X).anchor Ω l from D.far.comp late.far).eventually (L.holomorphic_strip B 0 0 (Fin.last n)),late.low]
    with x ht hx hg hf hl
  refine ⟨ht.continuousAt,fun i => ?_⟩
  have hj : AnalyticAt ℂ (L.jointPath (a x) bg i) ((x.2.re:ℂ),σ x.1 x.2.re) := by
    refine L.jointPath_analytic («b» := fun _ _ => 0) (fun j _ => hg j) (fun j _ _ => ?_)
    simpa only [point_zero] using (hf _ h₀ _ hl 0 (by simp)).2.2 j (Fin.le_last _)
  have hv : AnalyticAt ℝ (L.realPath (a x) (b x) i) x.2.re := by
    have hc : AnalyticAt ℂ (fun t => L.jointPath (a x) bg i (t,σ x.1 t)) x.2.re :=
      hj.comp_of_eq (analyticAt_id.prod hx.1) rfl
    have hr := (reCLM.analyticAt _).comp ((hc.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt x.2.re))
    refine hr.congr ?_
    filter_upwards [hx.2] with t he
    change _ = (L.path (a x) (fun j => bg j ∘ D.seed x.1) i t).re
    rw [joint_path_comp]
    exact congrArg (fun w => (L.jointPath (a x) bg i (t,w)).re) he
  exact hv.deriv.continuousAt

omit [l.NeBot] in
include hg h in
lemma Draft.bg_jets {j} (hj : L.dep j) : RecedingJets Ω (bg j (lift y)) 2 (fun x => b x j) z := by
  have ht := h.jets.comp (hg j hj).restrictScalars.contDiffAt
  exact ⟨ht.smooth.mono fun _ hx => hx.of_le (by norm_num),ht.value,fun k hk hh => ht.jets k hk (by omega)⟩

variable (he : ε ∈ Ioc (0:ℝ) (1/5))
include hg hs h u he
lemma Draft.taper_at_seed (i : Fin (n+1)) : ∀ᶠ x in Ω,L.TaperAt (a x) (b x) i ε B (z x) := by
  obtain ⟨Q,C,hr,hQ⟩ := h.sampling
  obtain ⟨S⟩ := hQ.attains hr hg hs univ_mem
  obtain ⟨M,hM⟩ := S.control B
  obtain ⟨R,_,hR⟩ := L.forward_estimate B M 2 1 (le_refl i)
  have hψ := h.jets
  have h₀ := ArcCenters.near_background hg hψ.value
  have ht := (show Tendsto (X).anchor Ω l from D.far.comp late.far).eventually (L.holomorphic_strip B M 2 i)
  filter_upwards [(show Tendsto (X).anchor Ω l from D.far.comp late.far).eventually (hR (1/8) (by norm_num)),(X).lower,h.regions hg u,S.rates,S.matchAt,hM,
    (S.grows i).eventually_ge_atTop 4,h₀,ht] with x hx hl hh hr hS hm h₁ h₀ ht
  refine taper_at hl ⟨he.1,by linarith [he.2]⟩ h₁ (hh.2 i) fun hw => ?_
  have hs' : L.rate (a x) (S.test x) i ((X).place x).re = (X).speed i x := hr i
  have hh' : (X).place x ∈ L.angularStrip (a x) (S.test x) i B 2 :=
    ⟨hl,by change _ ≤ 2/L.rate (a x) (S.test x) i ((X).place x).re; rw [hs',le_div_iff₀ (show 0 < (X).speed i x by linarith)];exact hw⟩
  have hi := (hx _ hm _ hh').phase_error
  rw [hS.1.path,hs'] at hi
  refine ⟨?_,hi.trans ((mul_le_mul_of_nonneg_left hw (by norm_num)).trans_eq (by norm_num))⟩
  change ContinuousAt (L.path (a x) (fun i => bg i ∘ D.seed x.1) i) (z x)
  rw [joint_path_comp]
  have hA := (ht _ hm _ hl _ hh'.2).2.2
  rw [point_re_im] at hA
  have hj := L.jointPath_analytic (i:=i) (fun k _ => h₀ k) (fun k hk _ => hA k hk)
  exact hj.continuousAt.comp_of_eq (continuousAt_id.prodMk hh.1) rfl

include hM hA hp in
theorem Draft.tapers : ∀ᶠ x in Ω,L.Tapers (a x) (b x) ε A B p (z x) := by
  rcases (Ω).eq_or_neBot with hm|hm
  · simp [hm]
  obtain ⟨Q,C,hr,hQ⟩ := h.sampling
  obtain ⟨_,T,_⟩ := hQ.fixedTest hr hg hs hM hA univ_mem 0 hp
  filter_upwards [T.taper_nesting he,eventually_all.mpr (h.taper_at_seed hg hs u he)] with x hx hg
  exact hx hg

include hM hA hp in
lemma Draft.gate_cap  :
    ∀ᶠ x in (X).belt i ε,JetCap 2 (χ x.1 i) (z x) ((|x.2.im|^(9))⁻¹) := by
  have hh := h.tapers hg hs u hM hA hp he
  obtain ⟨Q,C,hr,hQ⟩ := h.sampling
  obtain ⟨S⟩ := hQ.attains hr hg hs univ_mem
  have ht := S.junction_grade (i:=i) (y:=lift y) hh he.1
    (fun j hj => (h.bg_jets hg hj))
  obtain ⟨C',hD,hd⟩ := ht.cap (.of_forall fun x => by
    have h := L.taper_range (a x) (b x) i ε (z x)
    exact (Real.norm_of_nonneg h.1).trans_le h.2)
  filter_upwards [hd,TargetFamily.belt_prop (i:=i) hh,
    (((late.height (B:=B) (m:=m)).abs.const_mul C').eventually_le_const (by simp : C'*|(0:ℝ)| < 1)).filter_mono TargetFamily.belt_le] with x hx hh hu
  have hv : 0 < |x.2.im| := by
    apply abs_pos.mpr
    intro he
    have ht := hh.2.2.2.1
    rw [show ((X).place x).im = x.2.im from rfl,he,abs_zero,zero_mul] at ht
    linarith
  refine hx.weaken ?_
  change C'*((|x.2.im|⁻¹)^4)^2 ≤ (|x.2.im|^(4*2+1))⁻¹
  rw [← pow_mul,inv_pow,pow_succ |x.2.im| (4*2),mul_inv_rev]
  exact mul_le_mul_of_nonneg_right (by rw [← one_div,le_div_iff₀ hv];exact hu) (by positivity)


end Deck
end Hilbert16.Flags.Layout





