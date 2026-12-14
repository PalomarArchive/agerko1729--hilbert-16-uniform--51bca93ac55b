module

public import Hilbert16.Flags.ProfileLink

@[expose] public section

/-! At the terminal level the implicit transition only
requires an ordinary analytic section. -/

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

open TrialSegment Implicit
variable {F : (ι→ℂ) →L[ℂ] ℂ} {C : L.Register bg y} {J : Set (ι→ℂ)}
    {j : Junction n (ι→ℂ)} {e : Filter (j.ι × ℂ)}
local notation "T" => (P.motion L bg v)
local notation "𝒟" => (fun q => Tree.root (D.centralBranch q))
local notation "U" => (Complex.re ∘ j.phase)
local notation "Γ" => (fun x => P.swing L bg i v (j.after x))
local notation "Δ" => (fun x => stride F (j.before x) (j.after x))
local notation "γ" => (fun x => P.arc L bg (prev i) v (j.after x))
local notation "W" => (j.phase ∘ Prod.fst)

omit [Fintype ι] in
theorem stride_limit (ha : Tendsto (Prod.snd ∘ j.before) j.l (𝓝 (lift y)))
    (hb : Tendsto (Prod.snd ∘ j.after) j.l (𝓝 (lift y))) :
    Tendsto Δ j.l (𝓝 0) := by
  simpa only [comp_def,sub_self,map_zero,stride] using (F.continuous.continuousAt.tendsto.comp (ha.sub hb))

omit [Fintype ι] in
theorem stride_rate (ha : Tendsto (Prod.snd ∘ j.before) j.l (𝓝 (lift y)))
    (hb : Tendsto (Prod.snd ∘ j.after) j.l (𝓝 (lift y))) : Rate j.l U 0 Δ :=
  .bounded j.large ((stride_limit ha hb).norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1))

theorem ChordTest.terminal (hp : P.OrdinaryReady (lift y)) (hc : P.valid L bg C J)
    (hy : lift y ∈ J) (hd : D.Clean) (ht : AnalyticAt ℂ D.centerValue (lift y))
    (ha : Tendsto (Prod.snd ∘ j.before) j.l (𝓝 (lift y))) (hb : Tendsto (Prod.snd ∘ j.after) j.l (𝓝 (lift y)))
    (he : ∀ᶠ x in j.l,L.Balanced bg (j.after x) ∧ P.solves 0 (j.after x)) :
    P.ChordTest C J v D F 0 j := by
  let d := Δ
  let r := fun x => ‖d x‖
  let m := discs j.l r
  have hm : Tendsto Prod.fst m j.l := discs.base
  have he₁ : Tendsto (fun a : j.ι × ℂ => a.2) m (𝓝 0) := by
    refine squeeze_zero_norm' discs.width ?_
    simpa only [norm_zero,comp_def,r,d] using ((stride_limit (F:=F) ha hb).norm.comp hm)
  have he₂ : Tendsto (fun a : j.ι × ℂ => (j.after a.1).2+a.2 • v) m (𝓝 (lift y)) := by
    simpa only [comp_apply,zero_smul,add_zero] using (hb.comp hm).add (he₁.smul_const v)
  unfold ChordTest
  simp only [swing,↓reduceIte,Fin.val_zero]
  refine ⟨he.mono fun _ h => tipArc_zero hp _ h.1 h.2,m,?_,hp.tip_trial he₂ hc hy hm,hp.tip_slope he₂ hd ht⟩
  apply chord_discs
  exact .of_forall fun _ => by simp [r,d]

end Profile
end Hilbert16.Flags.Layout
