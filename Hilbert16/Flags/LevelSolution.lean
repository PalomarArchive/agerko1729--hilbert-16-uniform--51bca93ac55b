module

public import Hilbert16.Flags.ZoneHolomorphic
public import Hilbert16.Flags.SmoothIntermediate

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

def input (x : β) (z : ℂ) : Point n (ι → ℂ) := L.jointPoint bg (P.a x) (z,φ x z)

omit [Fintype ι] in
lemma scene_input (v : β → ℝ) (x : β) : (P.scene bg φ v).point x = P.input bg φ x (P.atHeight v x) :=
  Prod.ext (funext fun _ => congrArg Complex.exp (L.jointPath_at (fun _ _ => rfl) _).symm) rfl

def adjustment (x : β) (z : ℂ) := L.nearest bg (lift w) (U.centerRow i)
  (P.input bg (P.provision bg w U.root φ d) x z)

def layer (x : β) := prolong (P.provision bg w U.root φ d x) (lift w) (P.adjustment bg w φ U i d x)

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
include hg hs hp hi ha hb hv hM hA h₂ hd hj hf

theorem Data.layer_disc :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), (fun x => s x (z x)) =o[(X).part A p i δ] r ∧
      ∀ N,∀ᶠ x in (X).part A p i δ,L.RowDisc bg (lift w) i (U.centerRow i) S c (a x (z x)) (r x) N := by
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by linarith)
  let hp' := hp.outer.profile
  obtain ⟨g,h⟩ := ha.branch hg hs hp' hi
  let R := Corrects.proxy hg hs hp' ha h
  obtain ⟨C,ht⟩ := Corrects.entry hg hs hp' ha h hb hv (d+2)
  have hX := Corrects.provision_jets hg hs hp' ha h v (d+2) (by omega)
  have hY := (hX.drop (by omega)).drop hd'
  have hr := R.recedes hg hs hp' hv (R.predicts ht)
  have hm : (X).Vanishes (R.request v (R.pose v (P.observed (translate φ w (P.move bg w U.root)) v) (d+2)) (d+2))
    y bg U.root (d+3) := R.vanishes hg hs hp'
  filter_upwards [hY.solve_row hr.drop.drop hg hs hM hA h₂ hp hf hd hj P.far hX hr hm,
    hY.row_disc hr.drop.drop hg hs hM hA h₂ hp hf hd hj P.far hX hr hm] with δ hh ht
  simp only [scene_input] at hh ht
  exact ⟨hh.1,ht⟩

end Hilbert16.Flags.Layout.ArcCenters
