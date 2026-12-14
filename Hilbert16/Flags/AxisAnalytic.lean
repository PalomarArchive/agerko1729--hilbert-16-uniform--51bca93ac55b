module

public import Hilbert16.Flags.SeamReadiness
public import Hilbert16.Flags.AxisReading

@[expose] public section

/-! A signal analytic on the filter of restored real points
is analytic in the external independent pilot variables. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {l : Filter α} {B : ℝ} {n : ℕ} {f : Frame α} {L : Layout f l n}
open Layout Transfer
variable {bg : Fin (n+1)→(ι→ℂ)→ℂ} {P : Profile n ι} {D : Tree n (ι→ℂ) (n+1)}
    {a : β→α} {w : ℂ × (ι→ℂ)} {g : α → ℂ × (ι→ℂ)→ι→ℂ} {c : ℝ}


variable {s : Filter (Point n (ι→ℂ))} {H : Point n (ι→ℂ)→ℂ} {M : ℝ}

lemma State.center (hg : State e y g v 0) :
    Tendsto (fun x => (output g x).2) Ω (𝓝 (lift v)) := by
  let u : Z→ℝ := fun x => x.1.2
  let a : Z→α := fun x => x.1.1
  let φ : Z→ℂ→Y := fun x _ => lift x.2
  have hφ : Curves Ω u φ y 0 :=
    ⟨.of_forall (fun _ => ⟨analyticAt_const,.of_forall fun _ => rfl⟩),
      (analytic_lift _).continuousAt.tendsto.comp tendsto_snd,fun _ hk hu => (by omega)⟩
  exact (hg.curves (a:=a) hφ tendsto_fst).limit

theorem Readiness.hol [l.NeBot] (h : Readiness L bg y P g M)
    (hs : Tendsto (fun x => L.jointPoint bg x.1.1 (output g x)) (moving l B ×ˢ 𝓝 y) s)
    (hh : ∀ᶠ x in s,AnalyticAt ℂ H x) : Hol (moving l B) y L bg g H := by
  have hb : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  have ha := ArcCenters.near_background h.context.analytic ((h.carrier B).states 0).center
  have hd : Tendsto (fun x : Z => x.1.1) (moving l B ×ˢ 𝓝 y) l := tendsto_fst.comp tendsto_fst
  have hu : ∀ᶠ x in moving l B ×ˢ 𝓝 y,-B ≤ x.1.2 :=
    (tendsto_snd.comp tendsto_fst).eventually (eventually_mem_principal (Ici (-B)))
  filter_upwards [hs.eventually hh,ha,hu,hd.eventually (L.holomorphic_strip B 0 0 (Fin.last n))] with x hx ha hu hd
  exact hx.comp_of_eq (L.jointPoint_analytic bg (b:=fun _ _ => 0) ha (fun j _ => by
    simpa only [point_zero] using (hd _ hb _ hu 0 (by simp)).2.2 _ (Fin.le_last j))) rfl

end Hilbert16.Flags.RealProfile

