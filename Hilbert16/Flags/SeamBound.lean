module

public import Hilbert16.Flags.SeamRepilot
public import Hilbert16.Flags.SeamClock

@[expose] public section

/-! Testing the seam on real Gaussian pilots suffices for
finite orders along arbitrary analytic arcs. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
local notation "z₀" => (ofReal ∘ u)
variable {l : Filter α} {B : ℝ}
local notation "𝒞" => (α × ℝ) × (ℂ → (ι→ℂ))

variable {P : (ι→ℂ) → ℂ} {τ : α × ℝ → ℝ}
local notation "𝒫" => probes e y N
local notation "𝓤" => readArc F a φ

variable {n : ℕ} {f : Frame α} {L : Layout f l n}

variable {d : ℕ}
open DiscEstimate

def Bounds (L : Layout f l n) (B : ℝ) (y : ι → ℝ) (F : α→E→ℂ) (P : Y→ℂ) (N d : ℕ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {a : β→α} {Q : β→Gaussian.Request ι d},
    Tendsto a m l → (∀ᶠ x in m,-B ≤ (Q x).place.re) → (∀ x,(Q x).place.im=0) →
    Gaussian.Request.Receding Q y 0 m → ∀ᶠ x in m,
      TinyJet (F (a x) ∘ arc ((Q x).path y 1 0) - P ∘ (Q x).path y 1 0) N
        (clock L (a x,(Q x).place.re)) ((Q x).place.re:ℂ)

lemma Bounds.comparison (h : Bounds L B y F P N d) (hd : N ≤ d)
    (hf : ∀ᶠ x in moving l B ×ˢ 𝓝 y,AnalyticAt ℂ (F x.1.1) (enter (parameter x)))
    (hp : AnalyticAt ℂ P (lift y)) : Comparison (moving l B) y F P N (clock L) := by
  let m := probes (moving l B) y N
  let a : 𝒞 → α := fun x => x.1.1
  let u : 𝒞 → ℝ := fun x => x.1.2
  let Q : 𝒞 → Gaussian.Request ι d := fun x => repilot N d x.2 (u x)
  change ∀ᶠ x in m,_
  rcases m.eq_or_neBot with hm|hm
  · rw [hm];exact eventually_bot
  have ha : Tendsto (fun x => (a x,u x)) m (moving l B) := positions
  have hg : Curves m u Prod.snd y N := arcs
  have hh : ∀ᶠ x in moving l B,-B ≤ x.2 := tendsto_snd.eventually (eventually_mem_principal (Ici (-B)))
  have hv := h (m:=m) (a:=a) (Q:=Q) (tendsto_fst.comp ha) (ha.eventually hh) (fun _ => rfl) (hg.repilot d)
  filter_upwards [hv,hg.regular,(hg.reaches ha).eventually hf,hg.enter (a:=a),hg.limit.eventually hp.eventually_analyticAt]
    with x hx hr hf he hp k hk
  rw [he] at hf
  let H := F (a x) - P ∘ Prod.snd
  have hH : AnalyticAt ℂ H (arc x.2 (u x)) := hf.sub (hp.comp_of_eq analyticAt_snd rfl)
  have ht := compare_jet (y:=y) hr.1 hr.2 hd hk hH
  change ‖iteratedDeriv k (H ∘ arc x.2) (u x:ℂ)/(k.factorial:ℂ)‖ ≤ _
  rw [←ht]
  exact hx.coeff k hk

variable {Y' : Type} {A B' U p : ℝ} {drift : Option ℝ} {T : L.Moving m A B' U p drift}
  {D : Transfer.Tree n Y' (n+1)} {X : ℕ → β × ℂ → Transfer.Point n Y'} {k : ℕ}

lemma read_estimate (hs : T.SeamBound X k D N) (ht : ∀ᶠ x in m,T.a x = a x ∧ T.stage k x ≤ u x)
    (he : ∀ᶠ x in m,Layout.Moving.sectionAt x (D.root ∘ X (n+1) - fun z => D.centerValue (X 0 z).2)
        =ᶠ[𝓝 (u x:ℂ)] (readArc F a φ x - P ∘ φ x))
    (hf : ∀ᶠ x in m,AnalyticAt ℂ (readArc F a φ x - P ∘ φ x) (u x:ℂ)) :
    ∀ᶠ x in m,TinyJet (readArc F a φ x - P ∘ φ x) N (clock L (a x,u x)) (u x:ℂ) := by
  filter_upwards [hs,ht,he,hf] with x hs ht he hf
  have hh := (hs _ ht.2 (hf.congr he.symm)).congr he he.eq_of_nhds
  have hc : (T.val 0 (x,u x))⁻¹ = clock L (a x,u x) := by
    rw [←ht.1]
    exact clock_active
  rwa [hc] at hh

end Hilbert16.Flags.RealProfile


