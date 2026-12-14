module

public import Hilbert16.Flags.Deck
public import Hilbert16.Flags.Freezing.Jet

@[expose] public section

/-! A single vertical Taylor polynomial for each component of the
genuine seam gives the common seed of the angular interpolation. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

variable {g : β→ℂ→ι→ℂ} {x : β→ℂ} {N : ℕ} {t : ι→ℂ}

lemma RecedingJets.pi (h : ∀ j,RecedingJets m (t j) N (fun a z => g a z j) x) :
    RecedingJets m t N g x := by
  have hs := eventually_all.mpr fun j => (h j).smooth
  refine ⟨hs.mono fun _ hx => contDiffAt_pi.mpr hx,tendsto_pi_nhds.mpr fun j => (h j).value,fun k hk he => ?_⟩
  refine tendsto_order.mpr ⟨fun _ hu => .of_forall fun _ => hu.trans_le (norm_nonneg _),fun ε hε => ?_⟩
  filter_upwards [hs,eventually_all.mpr fun j => ((h j).jets k hk he).eventually_le_const (half_pos hε)] with a ha hb
  exact (Layout.jetSize.vector _ ha he (half_pos hε).le hb).trans_lt (half_lt_self hε)

namespace Layout.Deck
local notation "Ω" => late m B

def traceAxis (φ : ℂ→ι→ℂ) (j : ι) (u : ℝ) : ℂ := φ u j
def predict (d : ℕ) (φ : ℂ→ι→ℂ) (z : ℂ) (j : ι) := Vertical.field (traceAxis φ j) (d+2) z

variable {φ : ℂ→ι→ℂ} {u : ℝ} (d : ℕ) (j : ι)

lemma traceAxis.analytic (h : AnalyticAt ℂ φ u) : AnalyticAt ℝ (traceAxis φ j) u :=
  ((((ContinuousLinearMap.proj j : (ι→ℂ) →L[ℂ] ℂ).analyticAt _).comp h).restrictScalars.comp (ofRealCLM.analyticAt u))

lemma traceAxis.jet (h : AnalyticAt ℂ φ u) (k : ℕ) :
    iteratedDeriv k (traceAxis φ j) u = iteratedDeriv k φ (u:ℂ) j := by
  have ht : AnalyticAt ℂ (fun z => φ z j) u := ((ContinuousLinearMap.proj j : (ι→ℂ) →L[ℂ] ℂ).analyticAt _).comp h
  change iteratedDeriv k ((fun z => φ z j) ∘ ofReal) u = _
  rw [iteratedDeriv_line (s:=ofReal) (e:=1) (fun _ => ofRealCLM.hasDerivAt) ht,one_pow,one_mul,coordinate_jet h]

omit [Fintype ι] in
lemma predict_eq (φ : ℂ→ι→ℂ) (z : ℂ) : predict d φ z j = φ z.re j +
    ∑ k : Fin (d+2),TrialSegment.divided (k.val+1) z.im • (Complex.I^(k.val+1) * iteratedDeriv (k.val+1) (traceAxis φ j) z.re) := by
  rw [predict,Vertical.field,Finset.sum_apply,Finset.sum_range_succ',add_comm,← Fin.sum_univ_eq_sum_range]
  simp only [Vertical.term,iteratedDeriv_zero,pow_zero,one_mul,TrialSegment.divided,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]
  rfl

omit [Fintype ι] in
lemma predict_axis (φ : ℂ→ι→ℂ) (u : ℝ) : predict d φ u = φ u := by
  funext j
  simp [predict_eq,TrialSegment.divided]

variable (h : SeamJets m B y g)

include h in
lemma SeamJets.channel : Vertical.Recedes (fun x : β × ℂ => fun t => -lift y j + traceAxis (g x.1) j t) Prod.snd Ω := by
  refine ⟨h.regular.mono fun _ a => analyticAt_const.add (traceAxis.analytic j a.1),fun k => ?_,late.height⟩
  cases k with
  | zero =>
    have hu := (tendsto_pi_nhds.mp h.limit j).const_add (-lift y j)
    rw [neg_add_cancel] at hu
    simpa only [iteratedDeriv_zero,traceAxis] using hu
  | succ k =>
    refine (tendsto_pi_nhds.mp (h.jets (k+1) (by omega)) j).congr' ?_
    filter_upwards [h.regular] with a ha
    rw [iteratedDeriv_const_add (by omega),traceAxis.jet j ha.1]

omit [Fintype ι] in
lemma predict_centered (φ : ℂ→ι→ℂ) (c : ℂ) :
    (fun z => predict d φ z j) = fun z => c + Vertical.field (fun t => -c+traceAxis φ j t) (d+2) z := by
  funext z
  rw [predict_eq,Vertical.field,Finset.sum_apply,Finset.sum_range_succ',← Fin.sum_univ_eq_sum_range]
  have he (k : ℕ) : iteratedDeriv (k+1) (fun t => -c + traceAxis φ j t) z.re = iteratedDeriv (k+1) (traceAxis φ j) z.re :=
    iteratedDeriv_const_add (Nat.succ_pos _) _
  simp only [Vertical.term,he,iteratedDeriv_zero,pow_zero,one_mul,TrialSegment.divided,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]
  unfold traceAxis
  abel

include h in
lemma SeamJets.recede (N : ℕ) : RecedingJets Ω (lift y) N (fun x => predict d (g x.1)) Prod.snd := by
  refine RecedingJets.pi fun j => ?_
  have hj := h.channel j
  let F := fun x : β × ℂ => Vertical.field (fun t => -lift y j + traceAxis (g x.1) j t) (d+2)
  have hu : RecedingJets Ω 0 N F Prod.snd := by
    refine ⟨hj.real.mono fun _ a => (Vertical.analytic _ _ _ a).contDiffAt,tendsto_zero_iff_norm_tendsto_zero.mpr ?_,fun k _ _ => hj.jets k _⟩
    simpa only [norm_iteratedFDeriv_zero] using hj.jets 0 (d+2)
  have hv := hu.comp (G:=fun t => lift y j + t) (contDiffAt_const.add contDiffAt_id)
  rw [add_zero] at hv
  exact hv.congr (.of_forall fun x => Filter.Eventually.of_forall fun z => (congrFun (predict_centered d j (g x.1) (lift y j)) z).symm)

include h in
lemma SeamJets.defect : ∀ᶠ x in Ω,defectSize 2 (fun z => predict d (g x.1) z j) x.2 ≤ 3*|x.2.im|^d := by
  have hj := h.channel j
  have ha := (eventually_all_finset (Finset.range 3)).mpr fun k hk =>
    (hj.defects k (d+2) d (by have := Finset.mem_range.mp hk;omega)).bound zero_lt_one
  filter_upwards [ha] with x hx
  rw [predict_centered _ _ _ (lift y j),defectSize]
  have he (F : ℂ → ℂ) : CauchyGreen.dbar (fun z => lift y j+F z) = CauchyGreen.dbar F := by
    funext z;rw [CauchyGreen.dbar,CauchyGreen.dbar,fderiv_const_add]
  rw [he]
  apply le_trans (Finset.sum_le_sum (g:=fun _ => |x.2.im|^d) ?_) (by simp)
  intro k hk
  simpa only [abs_norm,one_mul,Real.norm_eq_abs,abs_pow,abs_abs] using hx k hk

end Layout.Deck
end Hilbert16.Flags


