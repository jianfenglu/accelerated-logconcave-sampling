import ColdStartV13.VisitTerminalGaussianScore
import ColdStartV13.VisitTerminalBoundedIBP
namespace ColdStartV13.VisitTerminalPhysicalWeak
open Real MeasureTheory
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitTerminalGaussianScore
open ColdStartV13.VisitTerminalReadGeometry ColdStartV13.VisitTerminalRankLift
open ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1700000
variable {C S E : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "ip" => inner ℝ
/-- Native lower read: its weak Gaussian-relative momentum score is β P_h(z+(1+h)f);
the actual h velocity of the moving read is represented by β P_h f on the same tape.
No conditional score, velocity, or separate integration-by-parts inputs are required. -/
theorem actual (m : Measure (Tape S C E)) [m.IsAddHaarMeasure] (p0 : Base S C E→ℝ)
    (hp0 : Differentiable ℝ p0) (hpos : ∀z,0<p0 z) [IsFiniteMeasure (densityLaw m (den p0))]
    (l e n : C) {χ h p : ℝ} (hl : ip l l=1+χ) (he : ip e e=1)
    (hle : ip l e=1) (hn : ip l n=0) (hen : ip e n=0) (hnn : ip n n=1)
    (hχ : 0≤χ) (hχ₁ : χ≤128/127) (hh : 0≤h) (hh' : h≤1/10) (hp : 10≤p) (hW : h*(p+2)≤3/2)
    (q:E) (φ:S×(E×E)→ℝ) (hφ : ContDiff ℝ 1 φ) (K:ℝ) (hK : ∀x,‖φ x‖≤K ∧ ‖fderiv ℝ φ x‖≤K) :
    let μ := densityLaw m (den p0)
    let r := path l e χ p h
    let v := speed l e χ p h
    let T := read (S:=S) (E:=E) n r
    let z := fun x=>source p0 x q l
    let f := fun x=>source p0 x q (e-l)
    Integrable (fun x=>x) μ → Integrable z μ → Integrable f μ →
    (∫x,fderiv ℝ φ (T x) (0,(0,q)) ∂μ) =
      (∫x,φ (T x)*ip q (line r x) ∂μ) -
      (∫x,φ (T x)*μ[fun a=>gain p*(z a+(1+h)*f a)|(inferInstance : MeasurableSpace (S×(E×E))).comap T] x ∂μ) ∧
    (∫x,φ (T x)*ip q (line v x) ∂μ) =
      ∫x,φ (T x)*μ[fun a=>gain p*f a|(inferInstance : MeasurableSpace (S×(E×E))).comap T] x ∂μ := by
  intro μ r v T z f hX hZ hF
  obtain ⟨hR,_,hRN,hVN,hVR⟩ := orthonormal l e n hl he hle hn hen hnn hχ hχ₁ hh hh' hp hW
  obtain ⟨h1,h2⟩ := normal (S:=S) n r v q hR hRN hVN hVR
  have hI (a:C×ℝ) : Integrable (fun x:Tape S C E=>ip q (line a x)) μ :=
    ((innerSL ℝ q).comp (line a)).integrable_comp hX
  have hz : Integrable (fun x=>gain p*(z x+(1+h)*f x)) μ := (hZ.add (hF.const_mul (1+h))).const_mul _
  have hf : Integrable (fun x=>gain p*f x) μ := hF.const_mul _
  have H := VisitTerminalBoundedIBP.tested m (den p0) (positive p0 hpos) (diff p0 hp0) T (dir r q)
    φ hφ K hK _ _ hz (hI r) (fun x=>(marks p0 hp0 hpos l e χ p h x q).1.symm)
  have V := VisitTerminalBoundedIBP.tested m (den p0) (positive p0 hpos) (diff p0 hp0) T (dir v q)
    φ hφ K hK _ _ hf (hI v) (fun x=>(marks p0 hp0 hpos l e χ p h x q).2.symm)
  change T (dir r q)=_ at h1
  change T (dir v q)=0 at h2
  rw [h1] at H; rw [h2] at V
  simp only [map_zero,integral_zero] at V
  exact ⟨H,sub_eq_zero.mp V.symm⟩
end
end ColdStartV13.VisitTerminalPhysicalWeak
#print axioms ColdStartV13.VisitTerminalPhysicalWeak.actual
