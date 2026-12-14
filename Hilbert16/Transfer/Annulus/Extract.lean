module

public import Hilbert16.Transfer.Annulus.Packet
public import Hilbert16.Transfer.Annulus.Projection

@[expose] public section

/-! The readout of one annular charge uses only bounded
ordinary arguments and an explicit monomial prefactor. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Site (edge extra extra_nonneg common_le)
variable {L : Law I} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {ε μ : ℝ}
namespace Scene
variable (H : Scene L J ε μ) (out : Bool) (n : ℕ) (p : Path I) (i : Band L out n)
  {v : Args Y} {y : Y}
open Root.Scene (ratio coord ratio_ne)

def args (out : Bool) (s : ℝ) (y : Y) (q Q w z : ℂ) : Args Y :=
  (Root.Scene.args out s y q Q w z,w⁻¹,ratio s q Q*Grid.log q w)
def pref (G : Grid) (n : ℕ) (q Q w : ℂ) := w^n / ratio G.s q Q^(G.K*n+n)
def read (σ : Bool) (κ : ℝ) (y : Y) (q Q w z : ℂ) :=
  (H.rows out n).read σ κ w (coord out L.G.s q Q) (args out L.G.s y q Q w z)
def pick (σ : Bool) (κ : ℝ) (y : Y) (q Q w z : ℂ) := pref L.G n q Q w * H.read out n σ κ y q Q w z

lemma powers_shift {c : Charge} {ℓ : ℕ} (hu : c.up ≤ n) (hl : ℓ ≤ n) (G : Grid) (hw : w ≠ 0) :
    pref G n q Q w * (w⁻¹)^(n-c.up+c.down) * (ratio G.s q Q)^(n-ℓ) *
      (ratio G.s q Q*Grid.log q w)^ℓ =
        (w^c.up/w^c.down) / (ratio G.s q Q)^(G.K*n) * (Grid.log q w)^ℓ := by
  have hh := ratio_ne G.s q Q
  rw [pref,pow_add,inv_pow,pow_add,pow_sub₀ _ hw hu,pow_sub₀ _ hh hl,mul_pow]
  field_simp

lemma slot_term (hw : w ≠ 0) (ho : out=false → w=q) (he : (H.site σ y q Q).atEnd out w) :
    let A := H.site σ y q Q
    A.term i.val w z = A.energy^n * pref L.G n q Q w * coord out L.G.s q Q^(L.index i.val) *
      H.slot out n i.val (args out L.G.s y q Q w z) * (L.parameter σ i.val).unit (L.shape i.val).exp w := by
  let p := i.val
  let c := L.level p
  let A := H.site σ y q Q
  have hn : edge c out=n := i.2.2
  have h₁ := A.split c out hw ho (L.bounds p).2.1
  have h₂ := A.energy_eq out he c
  rw [hn] at h₁ h₂
  have hh := L.finite_budget p i.2.1 n (band i)
  have h₃ := powers_shift (q:=q) (Q:=Q) n hh.1 hh.2.2.1 L.G hw
  let T := (L.parameter σ p).unit (L.shape p).exp w
  let C := coord out L.G.s q Q ^ c.high * wave L.G c out (ratio L.G.s q Q) (if out then ratio L.G.s w Q else 1)
  let D := ratio L.G.s q Q^(L.G.K*n)
  let W := w^c.up/w^c.down
  let X := H.tag p y*z^L.degree p*T
  change A.term p w z = _
  calc
    _ = X * A.energy^n * (C/D*W) * Grid.log q w ^ logs p := by
      rw [Site.term,Site.value,A.core_eq,Site.tone,Site.factor]
      change A.tag p * (A.seed c*A.phase c w*power (A.G.shape c).exp w) * T * Grid.log q w^logs p * z^L.degree p = _
      rw [h₂,mul_right_comm (A.seed c),h₁]
      change H.tag p y * (C/D*W*A.energy^n)*T*_*_ = _
      unfold X; ring
    _ = X * A.energy^n * C * ((w^c.up/w^c.down)/D*Grid.log q w^logs p) := by unfold W; ring
    _ = _ := by
      change _ * ((w^(L.level p).up/w^(L.level p).down)/ratio L.G.s q Q^(L.G.K*n)*Grid.log q w^logs p)=_
      rw [← h₃]
      simp only [slot,args,Root.Scene.args,X,C,T,A,c,p,Law.index]
      ring

theorem picked {κ : ℝ} (hw : w ∈ (L.G.region σ).region) (ho : out=false → w=q)
    (he : (H.site σ y q Q).atEnd out w) (hv : args out L.G.s y q Q w z ∈ box J L.G) :
    HasSum (fun i : Band L out n => Gevrey.gate κ (L.index i.val)*(H.site σ y q Q).term i.val w z)
      ((H.site σ y q Q).energy^n * H.pick out n σ κ y q Q w z) := by
  have hs := (H.packet out n).read hw hv κ (coord out L.G.s q Q)
  refine ((hs.mul_left (pref L.G n q Q w)).mul_left ((H.site σ y q Q).energy^n)).congr_fun ?_
  intro i
  rw [H.slot_term out n i ((L.G.region σ).nz hw) ho he]
  simp only [Packet.point,packet]
  ring

end Scene
end Hilbert16.Transfer.Sector.Annulus
