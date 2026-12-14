module

public import Hilbert16.Flags.ArcFollow
public import Hilbert16.Flags.ProfileSlide

@[expose] public section

/-! The genuine adjusted Jacobian on a disc differs by
a vanishing error from the current formal slope. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}

open Spectrum Grade GraphTangent Implicit
variable {κ : Type} {e : Filter (κ × ℂ)} {γ : κ → ℂ → Point n (ι→ℂ)}
    {t Z : κ × ℂ → ℂ} {H : Site L i (uncurry γ) t e} {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
local notation "𝓜" => H.masks
local notation "𝓦" => Complex.re ∘ Z
local notation "𝓡" => P.restore L bg (i.val+1)
local notation "𝓚" => pivot L bg (i.val+1) D v 𝓡

variable {a : κ → Point n (ι→ℂ)} {r : κ × ℂ → ℝ}
local notation "Γ" => (fun x => P.arc L bg i v (a x))
local notation "𝒚" => uncurry Γ
local notation "𝒙" => (fun x : κ × ℂ => lowerPoint i (𝒚 x))
local notation "𝒂" => (fun x : κ × ℂ => lowerPoint i (a (Prod.fst x)))
variable {J : Site L i (uncurry (fun x => P.arc L bg i v (a x))) t e}
local notation "𝓙" => J.masks


local notation "F" => Tree.root (D.centralBranch (i.val+1))

theorem Captured.pivot_smooth (hr : P.Captured L bg i v a e) (hp : P.Healthy bg J)
    (h : Active J bg c) (hf : samples L i 𝒚 t bg F S e) (k : ℕ) :
    ∀ᶠ x in e,ContDiffAt ℝ k 𝓚 (𝒂 x,x.2) := by
  have hk := ((hp.equation h hf v).exp k).regular
  filter_upwards [hr,hp.localRoot,hk] with x hh hs hk
  obtain ⟨r,hr⟩ := hh
  exact hr.smooth_pivot hs (arc_free (P:=P) (bg:=bg) (i:=i) (v:=v) (a x.1) x.2) rfl hk

set_option maxHeartbeats 1500000 in
theorem Captured.pivot_reads (hr : P.Captured L bg i v a e) (h : Active J bg c)
    (hf : samples L i 𝒚 t bg F S e) :
    ∀ᶠ x in e,(fun w => 𝓚 (𝒂 x,w)) =ᶠ[𝓝 x.2] F ∘ Γ x.1 := by
  filter_upwards [hr,h.late,(J.equivalent.mp hf).2] with x hr ha he
  obtain ⟨r,hr⟩ := hr
  have hc : ContinuousAt (lowerPoint i ∘ Γ x.1) x.2 :=
    (lowerPoint_analytic i _).continuousAt.comp (arc_continuous hr ha)
  filter_upwards [hc.eventually he] with w he
  let b := 𝓡 (shift v (𝒂 x) w)
  exact (he _ (L.rebuild_balanced bg ((𝒂 x).1,b)) (lower_point L bg (a x.1) b i)).trans
    (he _ (L.rebuild_balanced bg ((a x.1).1,b)) rfl).symm

theorem Captured.jacobian (hr : P.Captured L bg i v a e) (hp : P.Healthy bg J)
    (h : Active J bg c) (hg : P.Guarded L bg i 𝒚 t e) (hf : samples L i 𝒚 t bg F S e) :
    Tendsto (fun x => ds 𝓚 (𝒂 x,x.2) - DiscEstimate.gradient (P.slope L bg v D i (𝒚 x))) e (𝓝 0) := by
  have hd := gradient_error (hr.follows hp h hg (𝓙).phase_large (𝓙).surplus (𝓙).affordable) hf
  refine hd.congr' ?_
  filter_upwards [hr.pivot_reads h hf,hr.pivot_smooth hp h hf 1] with x he hk
  have hu : fderiv ℝ (fun w => 𝓚 (𝒂 x,w)) x.2 = ds 𝓚 (𝒂 x,x.2) :=
    ((hk.differentiableAt (by simp)).hasFDerivAt.comp x.2 (hasFDerivAt_prodMk_right _ _)).fderiv
  rw [← he.fderiv_eq,hu]

end Profile
end Hilbert16.Flags.Layout
