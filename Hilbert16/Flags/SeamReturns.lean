module

public import Hilbert16.Flags.FibreBundle
public import Hilbert16.Flags.SampleReturned

@[expose] public section

/-! Uniform repiloting covers both moving and fixed families
of independent targets for a prescribed gate. -/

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
    {b : (ι→ℂ)→ι→ℂ} {H : α→ℂ × (ι→ℂ)→ℂ}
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


variable {X' : L.TargetFamily m B («Y»:=ι→ℂ)}

lemma Accepts.sample [m.NeBot] (h : profiles M A B₀ p R₀ U q r k N hU)
    (hb : b=P.ordinary L bg) (hg : Section L B y bg P g y)
    (hB : B ≤ B₀) (hp : 2≤u) (hu : u<p) (hr : u≤(r:ℝ)) (hk : r ≤ k) (hd : k+2 ≤ d)
    (hX : P.Origin bg y X' φ d) : P.Returned bg X' y A u samples singles groups := by
  let ψ := Profile.interpolant y X' φ d
  let χ := state g X'.anchor ψ
  obtain ⟨C,hC⟩ := hX.seed.recedes
  obtain ⟨ht,hv⟩ := h hX.far (fun B => Pilot.gaussian (B:=B) hC)
  have hh : ∀ᶠ x in m,Contact (k+2) (χ x) (φ x) (X'.place x).re := by
    filter_upwards [hg.contact hX] with x hx
    exact ⟨hx.left,hx.right,fun j hj => hx.agrees j (hj.trans hd)⟩
  refine Profile.sample_returned hB ht hv.sample
    (hX.contains_packet ht.analytic hh hd hk ht.symmetry (ht.fixed.pos.le.trans ht.ample) hp hu hr)
    rfl (hX.raw_packet ht.analytic hh hd) ?_
  filter_upwards [hC.accurate] with x hx
  have he : ψ x (X'.place x)=X'.ord x := (request d (φ x) (X'.place x) (X'.ord x)).hits y 1 one_ne_zero hx
  change L.jointPoint bg (X'.anchor x) (X'.place x,b (ψ x (X'.place x)))=_
  rw [he,hb];rfl

lemma Accepts.batch (h : profiles M A B₀ p R₀ U q r k N hU)
    (hg : Section L B₀ y bg P g y) (hb : AnalyticAt ℂ b (lift y)) (hc : b (lift y)=lift y)
    (hs : ∀ᶠ x in 𝓝 (lift y),b (star x)=star (b x))
    (hB : R₀+2 ≤ B₀) (hp : 2≤u) (hu : u<q) (hq : q<U) (hw : U<p)
    (hr : u≤(r:ℝ)) (hk : r ≤ k) (hd : k+2 ≤ d) (ht : t.Enables A R₀ U r k) :
    ∀ᶠ a in l,∃ F' ∈ groups,F'.A=A ∧ F'.a=a ∧ P.CoversLandings bg y b u (d+1) F' := by
  let C₀ := Gaussian.Request.requests y d 2
  let ψ := fun x : Gaussian.Request ι d => x.path y 1 0
  have hv := Gaussian.Request.requests.receding y d 2
  have he : Gaussian.Request.Receding Prod.snd y 2 (l ×ˢ C₀) := Gaussian.Request.tendsto_requests.mp tendsto_snd
  obtain ⟨D₀,ε,T,hd',hh⟩ := Accepts.family (φ:=ψ) h hg.toCarrier hv rfl hB (hp.trans hu.le) hq hw (lt_add_one (-R₀))
  have hz : Profile.Universal C₀ ψ y d := fun {_ _ Q} hQ => ⟨Q,hQ,rfl⟩
  exact Profile.covers_fibres hh hd' hp hu hr hk hd hg hb hc hs ht (Pilot.gaussian hv) (Pilot.gaussian he) hz

end Hilbert16.Flags.RealProfile
