module

public import Hilbert16.Flags.ArcSpeed
public import Hilbert16.Flags.Variations.Direction

@[expose] public section

/-! On a transverse disc, canonical restoration gives genuine
simultaneous roots and the projected ordinary derivative. -/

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


omit [Fintype ι] in
theorem lower_point (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (u : X) (b : Y) (i : Fin (n+1)) :
    lowerPoint i (point L bg (lowerPoint i u) b) = lowerPoint i (point L bg u b) :=
  L.lower_rebuild (fun _ hj _ => ite_eq_left hj) rfl

theorem arc_continuous {w : ℂ} {R : ℝ} (h : P.Capture L bg (i.val+1) (shift v (lowerPoint i u) w) R)
    (ha : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (P.arc L bg i v u w).2) :
    ContinuousAt (P.arc L bg i v u) w := by
  have hh : ContinuousAt (shift v (lowerPoint i u)) w := by unfold shift;fun_prop
  exact (L.rebuild_analytic bg (w:=(u.1,𝓡 (shift v (lowerPoint i u) w))) ha).continuousAt.comp_of_eq
    (continuousAt_const.prodMk (h.continuous.comp hh)) rfl

set_option maxHeartbeats 1800000 in
theorem Captured.solves (hr : P.Captured L bg i v a e) (h : Active J bg c) (hg : P.Guarded L bg i 𝒚 t e) :
    ∀ᶠ x in e,∀ᶠ w in 𝓝 x.2,P.solves (i.val+1) (Γ x.1 w) := by
  filter_upwards [hr,h.late,hg.agree] with x hr ha he
  obtain ⟨r,hr⟩ := hr
  have ht : ContinuousAt (shift v (𝒂 x)) x.2 := by unfold shift;fun_prop
  have hc : ContinuousAt (lowerPoint i ∘ Γ x.1) x.2 :=
    (lowerPoint_analytic i _).continuousAt.comp (arc_continuous hr ha)
  filter_upwards [hc.eventually he,ht.eventually hr.near] with w he hh
  let b := 𝓡 (shift v (𝒂 x) w)
  have hd := he _ _ (L.rebuild_balanced bg ((𝒂 x).1,b)) (L.rebuild_balanced bg ((a x.1).1,b))
    (lower_point L bg (a x.1) b i) rfl
  exact hd.mp hh.2

theorem Captured.offset (hr : P.Captured L bg i v a e) (hp : P.Healthy bg J) :
    ∀ᶠ x in e,∀ d,Response.velocity Γ d x - d • v ∈ P.offsets := by
  refine velocity_offset (hr.slide hp).smooth ?_
  filter_upwards [hr] with x hh
  obtain ⟨r,hr⟩ := hh
  have ht : ContinuousAt (shift v (𝒂 x)) x.2 := by unfold shift;fun_prop
  refine ⟨(a x.1).2,0,?_⟩
  filter_upwards [ht.eventually hr.near] with w hw
  rw [sub_zero];exact hw.1

theorem Captured.follows (hr : P.Captured L bg i v a e) (hp : P.Healthy bg J)
    (h : Active J bg c) (hg : P.Guarded L bg i 𝒚 t e) (hz : Tendsto 𝓦 e atTop)
    (hu : (𝓙).Surplus 𝓦) (hc : CostsAtMost e (𝓙).V 𝓦) (d : ℂ) :
    Following J bg c Z (fun _ => d) (P.motion L bg v) d :=
  hg.follows h (hr.slide hp) hz hu hc (hc.growth J.large (hr.growth hp d)) (hr.solves h hg)
    ((hr.offset hp).mono fun _ h => h d)

end Profile
end Hilbert16.Flags.Layout
