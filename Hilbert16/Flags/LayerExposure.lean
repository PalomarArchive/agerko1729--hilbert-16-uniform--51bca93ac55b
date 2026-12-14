module

public import Hilbert16.Flags.ExposedChart
public import Hilbert16.Flags.LevelRegularity

@[expose] public section

/-! Implicit solutions of intermediate equations
along a Taylor approximation to the real branch. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)


def layerShift (x : β) (z : ℂ) := seed (P.equation bg w U.root φ x) d z + P.adjustment bg w φ U i d x z

lemma layer_eq (x : β) : P.layer bg w φ U i d x = prolong (φ x) (lift w) (P.layerShift bg w φ U i d x) := by
  funext z;simp [layer,prolong,provision,layerShift,add_smul,add_assoc]

lemma layer_trial (x : β) (z : ℂ) (s : ℂ) :
    L.trialPoint bg (lift w) (P.input bg (P.provision bg w U.root φ d) x z) s =
    L.aroundPoint bg (lift w) (P.a x) (φ x) (z,seed (P.equation bg w U.root φ x) d z + s) := by
  simp only [input,L.joint_trial,aroundPoint,provision,prolong,add_smul,add_assoc]

variable {P bg w F φ U i d} {v : β → ℝ} {V : Tree n (ι → ℂ) (n+1)}
  {c A p M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hj : i < Fin.last n)
  (hf : L.RowFreezes bg y A i (U.centerRow i) S)
local notation "T" => P.provision bg w U.root φ (d+2)
local notation "X" => P.scene bg T v
local notation "z" => P.atHeight v
local notation "s" => P.adjustment bg w φ U i (d+2)
local notation "a" => P.input bg T
local notation "r" => TargetFamily.discSize X (d+3)
local notation "σ" => P.layerShift bg w φ U i (d+2)
local notation "b" => (fun x => σ x (z x))
local notation "K" => (fun x => L.aroundPoint bg (lift w) (P.a x) (φ x))
local notation "Z" => (fun x => K x (z x,b x))
local notation "e" => TargetFamily.part X A p i
include hg hs hp hi ha hb hv hM hA h₂ hd hj hf

theorem Data.layer_exposure : ∀ᶠ δ in 𝓝[>] (0:ℝ),
    (∀ N,L.Exposure (e δ) bg (lift y) i (U.centerRow i) S P.a z Z N) ∧
    Tendsto (fun x => fderiv ℝ (L.trialField bg (lift w) (U.centerRow i) (a x (z x))) (s x (z x)))
      (e δ) (𝓝 (DiscEstimate.gradient c)) := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  obtain ⟨⟨Q,C,hr,hQ⟩,_⟩ := ha.regionsAt hg hs hp.outer.profile hi hb hv (d+2) (by omega)
  have hY := (hQ.drop (by omega)).drop hd'
  let D := fun x => s x (z x)
  have ht : ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in e δ,‖D x‖ ≤ r x :=
    (ha.layer_disc hg hs hp hi hb hv hM hA h₂ hd hj hf).mono fun _ h => (h.2 1).mono fun _ h => h.inside.le
  have hu := hY.select_exposed hr.drop.drop hg hs hM hA h₂ (lift w) hf hd D ht
  have he : (fun x => L.trialPoint bg (lift w) ((X).point x) (D x)) = Z := by
    funext x;rw [scene_input,P.layer_trial];rfl
  rw [he] at hu
  filter_upwards [hu,hY.row_secant hr.drop.drop hg hs hM hA h₂ hp hf hd hj P.far,ht] with δ hu hh ht
  refine ⟨hu,?_⟩
  have ht := hh.gradient.comp (discs.select ht)
  simp only [comp_def,scene_input] at ht
  exact ht

end Hilbert16.Flags.Layout.ArcCenters
