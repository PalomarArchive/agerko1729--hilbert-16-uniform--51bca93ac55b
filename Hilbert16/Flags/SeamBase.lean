module

public import Hilbert16.Flags.Intrinsic.ComplexGerm
public import Hilbert16.Flags.IndividualSolve

@[expose] public section

/-! A top representative is evaluated in the complexification
of the horizontal path parameter and the independent ordinary
variables. No uniform complex neighbourhood is required. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)

def enter : R →L[ℝ] E :=
  ofRealCLM.prodMap (ContinuousLinearMap.pi fun i => ofRealCLM.comp (ContinuousLinearMap.proj i))
def leave : E →L[ℝ] R :=
  reCLM.prodMap (ContinuousLinearMap.pi fun i => reCLM.comp (ContinuousLinearMap.proj i))
omit [Fintype ι] in
lemma leave_enter (x : R) : leave (enter x) = x := rfl

def parameter (x : Z) : R := (x.1.2,x.2)
def readField (F : α → E → ℂ) (x : Z) := F x.1.1 (enter (parameter x))
def Regular (F : E → ℂ) (x : R) :=
  AnalyticAt ℂ F (enter x) ∧ ∀ᶠ w in 𝓝 x,(F (enter w)).im = 0
def RealField (e : Filter (α × ℝ)) (y : ι → ℝ) (F : α → E → ℂ) :=
  ∀ᶠ x in e ×ˢ 𝓝 y,Regular (F x.1.1) (parameter x)

def direction (v : ι→ℝ) : E := (0,lift v)
def displace (v : ι→ℝ) (x : E × ℂ) := x.1+x.2 • direction v
def realMove (v : ι→ℝ) (x : R × ℝ) := x.1+x.2 • (0,v)
def jointTrial (v : ι→ℝ) (F : E → ℂ) := F ∘ displace v
def partialSlot (v : ι→ℝ) (F : E → ℂ) (x : E) := fderiv ℂ F x (direction v)
def slot (v : ι→ℝ) (F : α → E → ℂ) (j : ℕ) (a : α) := (partialSlot v)^[j] (F a)
def root (v : ι→ℝ) (F : α → E → ℂ) (a : α) := complexRoot enter leave 0 (jointTrial v (F a))
def real (v : ι→ℝ) (F : α → E → ℂ) (a : α) := realRoot 0 (reField enter (jointTrial v (F a)))

omit [Fintype ι] in
lemma enter_move (x : R) (t : ℝ) : enter (realMove v (x,t)) = displace v (enter x,t) := by
  rw [realMove,map_add,map_smul]
  exact congrArg _ (IsScalarTower.algebraMap_smul ℂ t (direction v)).symm

lemma move_analytic (p : E × ℂ) : AnalyticAt ℂ (displace v) p :=
  analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)

lemma Regular.along {F : ℂ × (ι→ℂ) → ℂ} {x : ℝ × (ι→ℝ)} {t : ℝ}
    (h : Regular F (realMove v (x,t))) : RealAlong (jointTrial v F) enter x t := by
  have hh := h.1
  rw [enter_move] at hh
  refine ⟨hh.comp (move_analytic _),?_⟩
  have ht : Continuous (realMove v) := by unfold realMove;fun_prop
  filter_upwards [(ht.tendsto (x,t)).eventually h.2] with p hp
  obtain ⟨x,t⟩ := p
  rwa [enter_move] at hp

lemma vertical_trial {F : ℂ × (ι→ℂ) → ℂ} {x : ℂ × (ι→ℂ)} {t : ℂ}
    (h : AnalyticAt ℂ F (displace v (x,t))) :
    verticalD (jointTrial v F) (x,t) = partialSlot v F (displace v (x,t)) := by
  have hh : HasDerivAt (fun c => displace v (x,c)) (direction v) t := by
    simpa only [displace,one_smul] using ((hasDerivAt_id' t).smul_const (direction v)).const_add x
  exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hh).deriv

def offset (v : ι→ℝ) (x : Z × ℝ) : Z := (x.1.1,x.1.2+x.2 • v)
omit [Fintype ι] in
lemma offset_parameter (x : Z × ℝ) : parameter (offset v x) = realMove v (parameter x.1,x.2) := by
  simp [parameter,offset,realMove,Prod.smul_mk,Prod.mk_add_mk]

omit [Fintype ι] in
lemma offset_continuous : Tendsto (offset v) ((Ω) ×ˢ 𝓝 (0:ℝ)) Ω := by
  refine (tendsto_fst.comp tendsto_fst).prodMk ?_
  have ht : Tendsto (fun x : Z × ℝ => x.1.2) ((Ω) ×ˢ 𝓝 (0:ℝ)) (𝓝 y) := tendsto_snd.comp tendsto_fst
  simpa using ht.add (tendsto_snd.smul_const v)

end Hilbert16.Flags.RealProfile



