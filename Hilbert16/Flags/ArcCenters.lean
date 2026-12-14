module

public import Hilbert16.Flags.ArcRequest

@[expose] public section

/-! Independent real centers with arbitrary receding
ordinary data and freely prescribed finite jets. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {B : ℝ} {y : ι → ℝ} (bg : Fin (n+1) → (ι → ℂ) → ℂ)
  {F : Point n (ι → ℂ) → ℂ} {w : ι → ℂ} {c : ℂ}

structure ArcCenters (L : Layout f l n) (m : Filter β) (B : ℝ) (y : ι → ℝ) where
  a : β → α
  far : Tendsto a m l
  u : β → ℝ
  lower : ∀ᶠ x in m,-B ≤ u x
  val : β → ι → ℝ
  near : Tendsto val m (𝓝 y)

namespace ArcCenters
variable {L} (P : L.ArcCenters m B y) (q : ℕ → β → ι → ℝ) (d : ℕ)

def base (x : β) : ℂ × (ι → ℂ) := (P.u x,lift (P.val x))
def center (x : β) := L.jointPoint bg (P.a x) (P.base x)
def field (F : Point n (ι → ℂ) → ℂ) (x : β) := F ∘ L.jointPoint bg (P.a x)

def sample (x : β) : Gaussian.Request ι d :=
  ⟨P.u x,lift (P.val x),P.val x,fun j => q (j.val+1) x⟩

lemma receding (hq : ∀ j,0 < j → Tendsto (q j) m (𝓝 0)) :
    Gaussian.Request.Receding (P.sample q d) y 0 m := by
  refine ⟨P.near,tendsto_pi_nhds.mpr (fun j => hq _ (by omega)),tendsto_const_nhds,.of_forall fun x => ?_⟩
  rw [Gaussian.Request.close,(P.sample q d x).real_taylor rfl]
  simp [sample]

lemma iterated_sample (x : β) (k : ℕ) (hk : 0 < k) (hd : k ≤ d) :
    iteratedDeriv k ((P.sample q d x).path y 1 0) (P.u x:ℂ) = lift (q k x) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Gaussian.Request.complexJet]
  exact (P.sample q d x).jet y 1 one_ne_zero ⟨j,hd⟩

variable {bg} [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include hg hs

theorem interior : Tendsto (P.center bg) m (L.interiorFilter bg (lift y)) := by
  let Q := P.sample (fun _ _ => 0) 1
  have ht := P.receding (fun _ _ => 0) 1 (fun _ _ => tendsto_const_nhds)
  exact request_interior (Q := Q) P.far P.lower hg hs ht Nat.one_pos (.of_forall fun _ => rfl)

omit [l.NeBot] hg hs [Fintype ι] in
lemma origin : Tendsto (P.center bg) m (L.originFilter y bg) := by
  intro S hS
  have h := eventually_iSup.mp hS B
  exact ((P.far.prodMk P.near).prodMk (tendsto_principal.mpr P.lower)).eventually h

lemma test {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀) : Tendsto (P.center bg) m W₀ :=
  (le_inf P.origin (P.interior hg hs)).trans hp.cover

theorem negligible (hd : 0 < d) (hq : ∀ j,0 < j → Tendsto (q j) m (𝓝 0))
    {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀) (k : ℕ) :
    Tendsto (fun x => iteratedDeriv k (L.onPath bg F (P.a x) ((P.sample q d x).path y 1 0)) (P.u x:ℂ)) m (𝓝 0) :=
  request_tiny (Q := P.sample q d) P.far P.lower hg hs (P.receding q d hq) hd (.of_forall fun _ => rfl) hp k

theorem regular {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg w F c W₀) :
    ∀ᶠ x in m,AnalyticAt ℂ (P.field bg F x) (P.base x) ∧
      fderiv ℂ (P.field bg F x) (P.base x) (0,w) = L.forced bg (0,w) F (P.center bg x) := by
  have hb : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  have ha : ∀ᶠ x in m,∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift (P.val x)) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : L.dep i
    · exact (((analytic_lift y).continuousAt.tendsto.comp P.near).eventually (hg _ hi).eventually_analyticAt).mono fun _ h _ => h
    exact .of_forall fun _ hj => (hi hj).elim
  filter_upwards [ha,(P.test hg hs hp).eventually hp.analytic,P.lower,P.far.eventually (L.holomorphic_strip B 0 0 (Fin.last n))]
    with x ha hf hu hd
  have hh : AnalyticAt ℂ (P.field bg F x) (P.base x) := hf.comp_of_eq (L.jointPoint_analytic bg (b := fun _ _ => 0) ha (fun j _ => by
    simpa only [point_zero] using (hd _ hb _ hu 0 (by simp)).2.2 _ (Fin.le_last j))) rfl
  refine ⟨hh,?_⟩
  let S := fun t : ℂ => ((P.u x:ℂ),lift (P.val x)+t • w)
  have hS : S 0 = P.base x := by simp [S,base]
  have hD : HasDerivAt S (0,w) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℂ) (P.u x:ℂ)).prodMk (((hasDerivAt_id' (0:ℂ)).smul_const w).const_add (lift (P.val x)))
  have he : P.field bg F x ∘ S = L.trialField bg w F (P.center bg x) :=
    funext fun t => congrArg F (L.joint_trial bg w _ _ _ t).symm
  have hw : L.trialPoint bg w (P.center bg x) 0 = P.center bg x := by rw [center,base,L.joint_trial,zero_smul,add_zero]
  have hu := hh.differentiableAt.hasFDerivAt
  rw [← hS] at hu
  have hv := hu.comp_hasDerivAt _ hD
  rw [hS,he] at hv
  have ht := L.trial_deriv bg w (F := F) (w := P.center bg x) (t := 0) (by rw [hw];exact ha) (by rw [hw];exact hf)
  rw [hw] at ht
  exact hv.unique ht

end ArcCenters
end Hilbert16.Flags.Layout



