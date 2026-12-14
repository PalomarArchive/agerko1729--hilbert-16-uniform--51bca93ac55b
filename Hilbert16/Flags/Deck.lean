module

public import Hilbert16.Flags.StageSample
public import Hilbert16.Flags.LayerDamping
public import Hilbert16.Flags.DepthPower

@[expose] public section

/-! The common angular interpolation of an entire finite vector of
restored variables. The independent samples all approach the real
axis in a fixed forward range. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

structure Deck (L : Layout f l n) (m : Filter β) (ι : Type) where
  a : β → α
  far : Tendsto a m l
  seed : β → ℂ → ι → ℂ
  row : Fin (n+1) → β → ℂ → ι → ℂ

namespace Deck

def late (m : Filter β) (B : ℝ) : Filter (β × ℂ) :=
  comap Prod.fst m ⊓ 𝓟 {x | -B ≤ x.2.re} ⊓ comap (im ∘ Prod.snd) (𝓝 0)

lemma late.far : Tendsto Prod.fst (late m B) m := tendsto_comap.mono_left (inf_le_left.trans inf_le_left)
lemma late.low : ∀ᶠ x in late m B,-B ≤ x.2.re := le_principal_iff.mp (inf_le_left.trans inf_le_right)
lemma late.height : Tendsto (im ∘ Prod.snd) (late m B) (𝓝 0) := tendsto_comap.mono_left inf_le_right

lemma late.arrives {s : Filter γ} {a : γ → β} {t : γ → ℂ} (ha : Tendsto a s m)
    (ht : ∀ᶠ x in s,-B ≤ (t x).re) (hv : Tendsto (im ∘ t) s (𝓝 0)) :
    Tendsto (fun x => (a x,t x)) s (late m B) :=
  le_inf (le_inf (tendsto_comap_iff.mpr ha) (tendsto_principal.mpr ht)) (tendsto_comap_iff.mpr hv)

lemma late.axis : Tendsto (fun x : β × ℂ => (x.1,(x.2.re:ℂ))) (late m B) (late m B) :=
  late.arrives late.far late.low tendsto_const_nhds

structure SeamJets (m : Filter β) (B : ℝ) (y : ι→ℝ) (top : β→ℂ→ι→ℂ) : Prop where
  regular : ∀ᶠ x in late m B,AnalyticAt ℂ (top x.1) x.2.re ∧
    ∀ᶠ t:ℝ in 𝓝 x.2.re,lift (retract (top x.1 t)) = top x.1 t
  limit : Tendsto (fun x => top x.1 x.2.re) (late m B) (𝓝 (lift y))
  jets : ∀ k:ℕ,0 < k → Tendsto (fun x => iteratedDeriv k (top x.1) (x.2.re:ℂ)) (late m B) (𝓝 0)

variable (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (B : ℝ)
  (u : β → ℂ → ι→ℂ) (i : Fin (n+1))

def background (x : β) (j : Fin (n+1)) := bg j ∘ u x
def scene : L.TargetFamily (late m B) B (Y:=ι→ℂ) :=
  ⟨D.a ∘ Prod.fst,Prod.snd,Or.inl (D.far.comp late.far),late.low,background bg u ∘ Prod.fst,uncurry u⟩
def point (x : β × ℂ) := L.jointPoint bg (D.a x.1) (x.2,u x.1 x.2)
def sample := D.scene bg B D.seed
def raw := D.point bg (D.row i)
def echoRow (x : β) (z : ℂ) := if z.im=0 then D.seed x z else D.row i x z
def echo := D.scene bg B (D.echoRow i)

def gates (ε : ℝ) (x : β) := L.gates (D.a x) (background bg D.seed x) ε
def component (j : ι) (x : β) (t : ℂ) := u x t j
def shift (ε : ℝ) (k : ℕ) (x : β) (t : ℂ) (j : ι) := fullBlend (D.gates bg ε x)
  (fun i => component (D.row i) j x) (component D.seed j x) k t
def stage (ε : ℝ) (k : ℕ) := D.scene bg B (D.shift bg ε k)

omit [Fintype ι] in
lemma scene_point (x : β × ℂ) : (D.scene bg B u).point x = D.point bg u x :=
  Prod.ext (funext fun _ => congrArg Complex.exp (L.jointPath_at (fun _ _ => rfl) _).symm) rfl

def active (A p : ℝ) := (D.sample bg B).part A p i
def overlap (A p : ℝ) := (D.sample bg B).overlap A p i
def protectedAt (A p : ℝ) (k : ℕ) (x : β × ℂ) :=
  L.Protected (D.a x.1) (background bg D.seed x.1) A B p k x.2

variable (y : ι→ℝ) (d : ℕ) (A p : ℝ)
local notation "Ω" => late m B

structure Draft (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (B : ℝ) (y : ι→ℝ) (d : ℕ) : Prop where
  jets : RecedingJets (late m B) (lift y) 3 (D.seed ∘ Prod.fst) Prod.snd
  sampling : (D.sample bg B).Sampling bg y d
  symmetric : ∀ᶠ x in late m B,D.seed x.1 (conj x.2) = conj ∘ D.seed x.1 x.2
  defect : ∀ j,∃ C,∀ᶠ x in late m B,defectSize 2 (component D.seed j x.1) x.2 ≤ C*|x.2.im|^d

structure Rows (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (B A p : ℝ) (d : ℕ) : Prop where
  axis : ∀ᶠ x in late m B,AnalyticAt ℂ (D.row (Fin.last n) x.1) x.2.re ∧
    D.row (Fin.last n) x.1 ∘ ofReal =ᶠ[𝓝 x.2.re] D.seed x.1 ∘ ofReal
  near : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∃ C,∀ᶠ x in D.active bg B i A p δ,‖D.row i x.1 x.2-D.seed x.1 x.2‖ ≤ C*|x.2.im|^(d+3)
  regular : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in D.active bg B i A p δ,ContDiffAt ℝ 3 (D.row i x.1) x.2 ∧
    D.row i x.1 (conj x.2) = conj ∘ D.row i x.1 x.2
  defect : ∀ i j,∀ᶠ δ in 𝓝[>] (0:ℝ),∃ t>0,∀ᶠ x in D.active bg B i A p δ,
    L.JetDamped i (D.raw bg i x) t (defectSize 2 (component (D.row i) j x.1) x.2)
  gap : ∀ i,i ≠ 0 → ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ t>0,∃ C,∀ᶠ x in D.overlap bg B i A p δ,
    ‖D.row i x.1 x.2-D.row (prev i) x.1 x.2‖ ≤ Real.exp (C-t*height i (D.raw bg i x))

end Deck
end Hilbert16.Flags.Layout



