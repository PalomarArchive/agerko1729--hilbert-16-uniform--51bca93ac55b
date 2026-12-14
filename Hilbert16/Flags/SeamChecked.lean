module

public import Hilbert16.Flags.SeamTestsProfile
public import Hilbert16.Flags.ProfileChecked
public import Hilbert16.Flags.Variations.SeamTransfer

@[expose] public section

/-! Restrict checked rows to a shorter backward range.
The criterion excludes higher cores at the same physical point. -/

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

variable {y' : ι→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric

variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}
local notation "ψ" => (fun x => Gaussian.Request.path (Q x) y 1 0)

variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : β→ℝ}
    {ha : Tendsto a m l} {T : L.Roaming m A R₀ U q 0}
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
local notation "𝒟" => restored P L bg a ha r k (state g a φ) φ

variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y')} {E' : Set (TestPath.FixedSet L bg y')}
local notation "Λ" => moving l B
local notation "X₀" => base L bg a φ b
local notation "X" => route 𝒟 bg ε X₀
local notation "W" => phase 𝒟 bg ε
local notation "C'" => Outward.single S E'
local notation "F₀" => (fun x => re (Gaussian.Request.place (Q x)))

variable {s : ℝ} {i : Fin (n+1)}

local notation "profiles" => Accepts L bg P g b y y' S E'

variable {D₀ : L.Deck m ι} {δ : ℝ} {w₁ : ι→ℂ}

omit [Fintype ι] [l.NeBot] in
lemma active_back (hB : B≤B₀) : D₀.active bg B i A p δ ≤ D₀.active bg B₀ i A p δ := by
  refine inf_le_inf (late.mono hB) (principal_mono.mpr ?_)
  intro x hx
  have hr := hx.1.1.1
  refine ⟨⟨⟨(neg_le_neg hB).trans hr,hx.1.1.2⟩,hx.1.2⟩,fun j hj h => ?_⟩
  exact hx.2 j hj ⟨⟨hr,h.1.2⟩,h.2⟩

omit [l.NeBot] in
lemma checked_back (h : P.Checked D₀ bg y' B₀ A p w₁ D) (hB : B≤B₀) : P.Checked D₀ bg y' B A p w₁ D := by
  intro i
  filter_upwards [h i] with δ hi
  obtain ⟨⟨H₀,hH⟩,hg,C,hC,hv⟩ := hi
  have hr := active_back (D₀:=D₀) (bg:=bg) (i:=i) (A:=A) (p:=p) (δ:=δ) hB
  have hk := tendsto_id.mono_left hr
  exact ⟨⟨Profile.reindex_site hk .rfl .rfl H₀,Profile.reindex_active hk .rfl .rfl hH⟩,
    hg.reindex hk .rfl .rfl,C,hC,hv.filter_mono hr⟩

lemma Access.check {hU : 2 ≤ U}
    {ht : (𝒟).Data bg y' M A B₀ p r N}
    (h : Access 𝒟 X₀ ht R₀ U q hU S E') (hc : P.Checks C' w₁ D) (hB : B≤B₀) :
    P.Checked 𝒟 bg y' B A p w₁ D := by
  have ht' := ((ht.packet X₀).accepted (TestPath.FixedSet.register E') h.sample).1
  exact checked_back (hc.1.checked hc.2 ht ht') hB

end Hilbert16.Flags.RealProfile



