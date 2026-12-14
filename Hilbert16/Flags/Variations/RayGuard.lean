module

public import Hilbert16.Flags.Variations.RayRow
public import Hilbert16.Flags.ProfileRegular

@[expose] public section

/-! Transfer the equations from a captured reduced input to
the actual restored input on the same ray. -/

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


theorem SolvedRay.solves (hr : P.SolvedRay L bg i m a t seed g z)
    (hg : P.Guarded L bg i z t m) : ∀ᶠ r in m,P.solves (i.val+1) (z r) := by
  filter_upwards [hr.value,hr.captured,hg.agree] with r hv hh he
  obtain ⟨_,hh⟩ := hh
  let u := L.jointPoint bg (a r) (t r,seed r (t r))
  let c := P.rayRow L bg i (a r) (seed r) (t r)
  have hw : point L bg u c = z r := by rw [hv,point,L.joint_rebuild];rfl
  have h₁ := (lower_point L bg u c i).trans (congrArg (lowerPoint i) hw)
  have h₂ : L.Balanced bg (z r) := by rw [hv];exact L.joint_balanced _ _ _
  exact (he.self_of_nhds _ _ (L.rebuild_balanced bg ((lowerPoint i u).1,c)) h₂ h₁ rfl).mp hh.here.2

theorem SolvedRay.guarded (hr : P.SolvedRay L bg i m a t seed g z)
    (hp : P.Guarded L bg i z t m) (h : Active H bg y) (hg : RayPilot H a g) :
    H.masks.Live t (fun r => P.rayRow L bg i (a r) (seed r)) :=
  hr.live (hp.healthy h (hr.solves hp)) h hg

end Hilbert16.Flags.Layout.Profile

