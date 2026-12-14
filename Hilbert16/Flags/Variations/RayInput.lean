module

public import Hilbert16.Flags.ProfileHealth
public import Hilbert16.Flags.PartialRegion

@[expose] public section

/-! Ordinary inputs on a ray. For differentiation at a solved
input the holomorphic pilot is shifted by a constant into the
same affine offset space, so that all the values match there. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Response
variable {α κ ι : Type} [Fintype ι] {l : Filter α} {m : Filter κ} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i : Fin (n+1)}
    {P : Profile n ι} {a : κ → α} {t : κ → ℂ} {z : κ → Point n (ι → ℂ)}
    {g seed : κ → ℂ → ι → ℂ} {H : Site L i z t m} {y : ι → ℂ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "M" => H.masks

def rayInput (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1))
    (a : α) (h : ℂ → Y) (t : ℂ) := lowerPoint i (L.jointPoint bg a (t,h t))

def rayRow (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (i : Fin (n+1)) (a : α) (h : ℂ → Y) := P.restore L bg (i.val+1) ∘ rayInput L bg i a h

def pilot (g : κ → ℂ → Y) (z : κ → X) (t : κ → ℂ) (r : κ) (u : ℂ) :=
  g r u + ((z r).2 - g r (t r))

omit [Fintype ι] in
lemma pilot_value (r : κ) : pilot g z t r (t r) = (z r).2 := add_sub_cancel _ _

structure RayPilot (H : Site L i z t m) (a : κ → α) (g : κ → ℂ → Y) : Prop where
  free : ∀ᶠ r in m,∀ j ≤ i,¬L.dep j → AnalyticAt ℂ (L.path (a r) (fun _ _ => 0) j) (t r)
  scales : ∀ j ≤ i,¬L.dep j → ∀ N,ExpJets m H.masks.V N
    (fun r => Complex.exp ∘ L.path (a r) (fun _ _ => 0) j) t
  hol : ∀ᶠ r in m,AnalyticAt ℂ (g r) (t r)
  ordinary : ∀ N,ExpJets m H.masks.V N g t

variable (hg : RayPilot H a g) (h : Active H bg y)
include hg h

theorem RayPilot.growth (N : ℕ) : ExpJets m (M).V N (pilot g z t) t := by
  have ht : ExpBound m (M).V (fun r => -g r (t r)) :=
    ((hg.ordinary 0).size 0 le_rfl).of_le (.of_forall fun r => by rw [norm_neg,norm_iteratedFDeriv_zero])
  have hz : ExpBound m (M).V (fun r => (z r).2) := ExpBound.bounded (M).large
    (h.base.norm.eventually_le_const (lt_add_one _))
  have hc := hz.add ht (M).large
  simp only [← sub_eq_add_neg] at hc
  exact (hg.ordinary N).add (ExpJets.const _ hc) (M).large

local notation "Q" => fun r u => L.jointPoint bg (a r) (u,pilot g z t r u)

theorem RayPilot.live (hz : ∀ᶠ r in m,z r = L.jointPoint bg (a r) (t r,(z r).2)) :
    (M).Live t (fun r => rayInput L bg i (a r) (pilot g z t r)) := by
  have he : ∀ᶠ r in m,(Q) r (t r) = z r := hz.mono fun r hv => by
    dsimp only;rw [pilot_value];exact hv.symm
  have hb : Tendsto (fun r => ((Q) r (t r)).2) m (𝓝 y) :=
    h.base.congr' (he.mono fun _ hh => congrArg Prod.snd hh.symm)
  have hs (j) (hj : j ≤ i) : ExpBound m (M).V (fun r => ((Q) r (t r)).1 j) :=
    (h.scales _ hj).of_le (he.mono fun r hh => by rw [hh])
  refine ⟨_,.pure (fun k => ?_) ?_⟩
  · refine L.balanced_jets (q:=Q) (x:=t) (M).large
      (.of_forall fun _ => .of_forall fun _ => L.joint_balanced bg _ _) hb
      (fun j hj => (h.analytic j hj).restrictScalars.contDiffAt) (hg.growth h k) hs ?_
    intro j hj hd
    apply (hg.scales j hj hd k).congr
    exact .of_forall fun r => .of_forall fun u => by
      simp only [jointPoint,L.jointPath_free hd (fun _ _ => 0),comp_apply]
  filter_upwards [hg.free,hg.hol,h.late] with r hf hh ha
  have hp : AnalyticAt ℂ (pilot g z t r) (t r) := hh.add analyticAt_const
  exact (L.joint_lower bg ha hf).comp_of_eq (analyticAt_id.prod hp) (Prod.ext rfl (pilot_value ..))

end Hilbert16.Flags.Layout.Profile

