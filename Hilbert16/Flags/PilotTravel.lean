module

public import Hilbert16.Flags.SeamReadiness
public import Hilbert16.Flags.VoyageReal

@[expose] public section

/-! Pulling a full profile back along any converging independent
pilot. The requested delay sets the backstep before choosing
the band widths or the number of derivatives to interpolate. -/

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

variable {φ : β→ℂ→ι→ℂ} {N : ℕ}
local notation "F" => field L bg g D
local notation "g₁" => inheritState v F g
local notation "P₁" => Profile.step P (lift v) D
open Layout.Deck Metric

variable {C : ℝ} {d : ℕ} {Q : β → Gaussian.Request ι d}

variable {A p ε U q M R₀ B₀ : ℝ} {r k : ℕ} {u : ℝ}
    {ha : Tendsto a m l}
     {H : α→ℂ × (ι→ℂ)→ℂ}
local notation "b" => P.ordinary L bg
local notation "𝒟" => restored P L bg a ha r k (state g a φ) φ

variable {J : Set (ι→ℂ)} [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
local notation "Λ" => moving l B
local notation "X₀" => base L bg a φ b
local notation "X" => route 𝒟 bg ε X₀
local notation "W" => phase 𝒟 bg ε
local notation "C'" => Outward.single S E'
local notation "F₀" => (fun x => re (Gaussian.Request.place (Q x)))

variable {s : ℝ} {i : Fin (n+1)}

variable {t : PanelGate l} {hU : 2≤U}
local notation "G₀" => rawGate L bg y P g b
local notation "V" => rawTriple L bg y P g b
local notation "samples" => GateRegister.samples G₀ t
local notation "singles" => GateRegister.individuals G₀ t
local notation "groups" => GateTriple.groups V t
local notation "profiles" => Accepts L bg P g b y y samples singles
attribute [local irreducible] Layout.sampleBorder

variable {u' : ℝ} {U₁ : ι→ℂ}

variable [m.NeBot]

theorem Readiness.travel (h : Readiness L bg y P g M)
    (hf : ((V).register t).panel.Fits J D) (hj : b ⁻¹' J ∈ 𝓝 (lift y))
    (ha : Tendsto a m l) (hφ : ∀ B,Pilot m B y φ) (d : ℕ) :
    ∃ A B U R₀ : ℝ,∃ T : L.Roaming m A R₀ U 2 0,
    ∃ W' : Fin (n+1)→β × ℂ→ℂ,∃ X' : ℕ→β × ℂ→Point n Y,
      T.Traversal W' X' J D ∧ T.a =ᶠ[m] a ∧ (∀ x,T.stage d x ≤ 0) ∧
      T.points 0 (T.zone 0) ≤ late m B ∧ X' 0 = X₀ ∧
      (∀ i,W' i = coord i ∘ X' (i.val+1)) ∧
      (∀ᶠ x in m,∀ i : Fin (n+1),X' (i.val+1) (x,0)=L.jointPoint bg (a x) (0,g (a x) (0,φ x 0))) ∧
      (Hol (moving l B) y L bg g D.root →
        ∀ᶠ x in m,AnalyticOnNhd ℝ (fun u : ℝ => D.root (X' (n+1) (x,u))) (Ici 0)) := by
  let H := h.packet
  let R₀ : ℝ := 10*d+1
  obtain ⟨U,hq,p,hp,B,hB,N,hU,ht⟩ := H.adequate t R₀ 2 le_rfl
  obtain ⟨A,r,ht⟩ := ht.exists
  obtain ⟨k,ht⟩ := ht.exists
  obtain ⟨hv,hs⟩ := ht ha hφ
  have he := (h.carrier B).rays ha ((hφ B).rays (r+2))
  obtain ⟨ε,T,hT,ht⟩ := hs.voyage hB le_rfl hq hp he (lt_add_one (-R₀))
  have hf' : (Outward.single samples singles).panel.Fits J D := ⟨hf.legal,((V).pair t).checked hf.checked⟩
  have hd (x) : T.stage d x ≤ 0 := by rw [Moving.stage,hT];dsimp [R₀];linarith
  have hb : 0 ≤ B := le_trans (by unfold R₀;positivity) hB
  exact ⟨A,B,U,R₀,T,_,_,ht.traversal hf' (hφ B) H.analytic hj,seam_anchors ht.site,hd,
    ht.site.late ht.back,rfl,fun _ => rfl,ht.at_zero hb,
    fun hh => ht.ray (hφ B) (h.sectionAt B) hh (.of_forall fun x => (T.stage_mono (Nat.zero_le d) x).trans (hd x))⟩

end Hilbert16.Flags.RealProfile

