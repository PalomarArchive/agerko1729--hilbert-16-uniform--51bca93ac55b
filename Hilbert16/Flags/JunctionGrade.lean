module

public import Hilbert16.Flags.PathGrade
public import Hilbert16.Flags.TaperGrade
public import Hilbert16.Flags.StageRoot

@[expose] public section

/-! Derivative estimates on the selected junctions. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {m : Filter β} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {B : ℝ} {P : L.TargetFamily m B (Y:=Y)} {bg : Fin (n+1) → Y → ℂ} {K : Set Y}
  (S : P.Attains bg K) {i j : Fin (n+1)} {N : ℕ}


variable {A p ε : ℝ}
local notation "χ" => (fun x => L.gates (P.anchor x) (P.background x) ε)
local notation "R" => (fun x => |Complex.im (P.place x)|⁻¹)

def belt (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (ε : ℝ) :=
  m ⊓ 𝓟 {x | Highest (L.gates (P.anchor x) (P.background x) ε) (P.place x) i ∧
    ¬ L.gates (P.anchor x) (P.background x) ε i =ᶠ[𝓝 (P.place x)] 1}

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] in
lemma belt_le : P.belt i ε ≤ m := inf_le_left

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] in
lemma belt_here : ∀ᶠ x in P.belt i ε,Highest (χ x) (P.place x) i ∧ ¬χ x i =ᶠ[𝓝 (P.place x)] 1 :=
  eventually_inf_principal.mpr (.of_forall fun _ h => h)

variable (h : ∀ᶠ x in m,L.Tapers (P.anchor x) (P.background x) ε A B p (P.place x))
include h
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] in
lemma belt_prop : ∀ᶠ x in P.belt i ε,
    P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i (5*ε) ∧
    (i ≠ 0 → P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p (prev i) (5*ε)) ∧
    P.speed i x * Real.cos (P.path i x).im ∈ Ico (ε/4) (5*ε) ∧
    1/4 ≤ |(P.place x).im| * P.speed i x ∧ χ x i =ᶠ[𝓝 (P.place x)] L.taperValue (P.anchor x) (P.background x) i ε := by
  filter_upwards [h.filter_mono belt_le,belt_here] with x hx ht
  exact hx.highest_belt ht.1 ht.2

include S in
theorem Attains.junction_grade {y : Y} (he : 0 < ε)
    (hg : ∀ i,L.dep i → RecedingJets m (bg i y) N (fun x => P.background x i) P.place) :
    GradedJets (P.belt i ε) (fun x => (R x)^4) N (fun x => χ x i) P.place := by
  have hh := belt_prop (i:=i) h
  have hm : Tendsto id (P.belt i ε) m := tendsto_id.mono_left belt_le
  have hw : ∀ᶠ x in P.belt i ε,|(P.place x).im| * P.speed i x ≤ 2 := hh.mono fun _ h => h.1.1.1.2.1
  have hG : GradedJets (P.belt i ε) (P.grade i) N (P.fieldAt i) P.place :=
    (S.reindex hm).path_grade (i:=i) (fun j hj => (hg j hj).mono belt_le) hw
  refine (hG.taper he ?_).congr (hh.mono fun _ h => h.2.2.2.2.symm)
  filter_upwards [hh,hw,((S.grows i).eventually_ge_atTop 2).filter_mono belt_le] with x hx hw hu
  let t := |(P.place x).im|
  let D := P.speed i x
  let C := Real.cos (P.path i x).im
  have hb : 1/4 ≤ t*D := hx.2.2.2.1
  have hD : 0 < D := by linarith
  have ht : 0 < t := pos_of_mul_pos_left ((by norm_num : (0:ℝ)<1/4).trans_le hb) hD.le
  have ht' : t ≤ 1 := by nlinarith only [hw,mul_le_mul_of_nonneg_left hu ht.le]
  have hc : 0 ≤ C := (pos_of_mul_pos_right ((div_pos he (by norm_num)).trans_le hx.2.2.1.1) hD.le).le
  have hq : D ≤ 2*t⁻¹ := (le_div_iff₀ ht).mpr (by rw [mul_comm];exact hw)
  have hq' : t⁻¹ ≤ 4*D := by rw [← one_div,div_le_iff₀ ht];linarith
  change t ∈ Ioc 0 1 ∧ D^3 ≤ 8*(t⁻¹)^3 ∧ |(P.path i x).im| ≤ Real.pi/2 ∧ t⁻¹*C ∈ Icc 0 (20*ε)
  refine ⟨⟨ht,ht'⟩,(pow_le_pow_left₀ hD.le hq _).trans_eq (by ring),hx.1.1.1.2.2,by positivity,?_⟩
  have hh : D*C < 5*ε := hx.2.2.1.2
  linarith only [mul_le_mul_of_nonneg_right hq' hc,hh]

end Hilbert16.Flags.Layout.TargetFamily

