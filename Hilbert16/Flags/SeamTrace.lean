module

public import Hilbert16.Flags.GaussianSeam

@[expose] public section

/-! A travelling expansion on each Gaussian pilot controls
the analytic field and its horizontal coefficients. -/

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
variable {b c : ℝ}
open Transfer
variable {J : Set (ι→ℂ)} {D : Tree n (ι→ℂ) (n+1)}
  {Q : β→Gaussian.Request ι d} {A B' U p : ℝ} {drift : Option ℝ}
  {T : L.Moving m A B' U p drift}
  {X : ℕ → β × ℂ → Point n (ι→ℂ)} {W : Fin (n+1)→β × ℂ→ℂ}
local notation "ψ" => (fun x => Gaussian.Request.path (Q x) y 1 0)
local notation "w" => (fun x => re (Gaussian.Request.place (Q x)))

structure Trace (T : L.Moving m A B' U p drift) (X : ℕ→β × ℂ→Point n (ι→ℂ))
    (D : Tree n (ι→ℂ) (n+1)) (F : α→E→ℂ) (P : Y→ℂ) (a : β→α) (φ : β→ℂ→Y) (u : β→ℝ) : Prop where
  reaches : ∀ᶠ x in m,T.a x=a x ∧ T.stage (2*D.trimCost+1) x ≤ u x
  terminal : ∀ x,D.centerValue (X 0 x).2=P (φ x.1 x.2)
  reads : ∀ᶠ x in m,Layout.Moving.sectionAt x (D.root ∘ X (n+1)) =ᶠ[𝓝 (u x:ℂ)] readArc F a φ x

lemma Trace.estimate [m.NeBot]
    (ht : Trace T X D F P a ψ w) (hr : Gaussian.Request.Receding Q y 0 m)
    (ha : Tendsto a m l) (hb : ∀ᶠ x in m,-B ≤ (Q x).place.re)
    (hf : ∀ᶠ x in moving l B ×ˢ 𝓝 y,AnalyticAt ℂ (F x.1.1) (enter (parameter x)))
    (hp : AnalyticAt ℂ P (lift y))
    (hh : T.Traversal W X J D) (hc : D.Cleared J 0) (hs : T.SidePhase W)
    (he : T.EdgeDecay W X 0 D le_rfl) :
    ∀ᶠ x in m,TinyJet (F (a x) ∘ arc (ψ x) - P ∘ ψ x) N (clock L (a x,w x)) (w x:ℂ) := by
  have hz : T.Pilot (fun x => D.centerValue (X 0 x).2) (P (lift y)) := by
    simp only [ht.terminal]
    exact hr.pilot T hp
  refine read_estimate (φ:=ψ) (hh.seam hc hs he hz N) ht.reaches ?_ ?_
  · filter_upwards [ht.reads] with x hx
    filter_upwards [hx] with t hu
    exact congrArg₂ (·-·) hu (ht.terminal (x,t))
  have hr' : Tendsto (fun x => ((a x,w x),(Q x).center)) m (moving l B ×ˢ 𝓝 y) :=
    (ha.prodMk (tendsto_principal.mpr hb)).prodMk hr.value
  have hu := ((analytic_lift y).continuousAt.tendsto.comp hr.value).eventually hp.eventually_analyticAt
  filter_upwards [hr'.eventually hf,hu] with x hx hu
  have hφ := (Q x).analytic y 1 0 (w x:ℂ)
  have hh := (Q x).first y 1
  exact (hx.comp_of_eq (analyticAt_id.prod hφ) (Prod.ext rfl hh)).sub (hu.comp_of_eq hφ hh)

def Traces (L : Layout f l n) (B : ℝ) (y : ι→ℝ) (F : α→E→ℂ) (P : Y→ℂ) (d : ℕ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {a : β→α} {Q : β→Gaussian.Request ι d},
    Tendsto a m l → (∀ᶠ x in m,-B ≤ (Q x).place.re) → (∀ x,(Q x).place.im=0) →
    Gaussian.Request.Receding Q y 0 m →
    ∃ (J : Set (ι→ℂ)) (D : Tree n (ι→ℂ) (n+1)) (A B' U p : ℝ) (drift : Option ℝ)
      (T : L.Moving m A B' U p drift)
      (X : ℕ→ β × ℂ → Point n (ι→ℂ)) (W : Fin (n+1)→β × ℂ→ℂ),
        Trace T X D F P a (fun x => (Q x).path y 1 0) (fun x => (Q x).place.re) ∧
        T.Traversal W X J D ∧ D.Cleared J 0 ∧ T.SidePhase W ∧ T.EdgeDecay W X 0 D le_rfl

lemma Traces.bounds (h : Traces L B y F P d)
    (hf : ∀ᶠ x in moving l B ×ˢ 𝓝 y,AnalyticAt ℂ (F x.1.1) (enter (parameter x)))
    (hp : AnalyticAt ℂ P (lift y)) : Bounds L B y F P N d := by
  intro β m _ a Q ha hb hz hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ht,h,hc,hs,he⟩ := h ha hb hz hr
  exact ht.estimate hr ha hb hf hp h hc hs he

lemma Traces.measured (h : ∀ N : ℕ,∃ d ≥ N,Traces L B y F P d)
    (hf : ∀ᶠ x in moving l B ×ˢ 𝓝 y,AnalyticAt ℂ (F x.1.1) (enter (parameter x)))
    (hp : AnalyticAt ℂ P (lift y)) (N : ℕ) : Measured L B y F (P (lift y)) N := by
  obtain ⟨d,hd,ht⟩ := h N
  exact ⟨hf,P,hp,rfl,d,hd,Traces.bounds ht hf hp⟩

end Hilbert16.Flags.RealProfile


