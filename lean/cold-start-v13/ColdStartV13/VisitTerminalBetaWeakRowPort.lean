import ColdStartV13.VisitTerminalBetaRowNormal

namespace ColdStartV13.VisitTerminalBetaWeakRowPort
open Real MeasureTheory
open ColdStartV13.VisitTerminalReadGeometry ColdStartV13.VisitTerminalSpatialMotion
open ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitTerminalBetaRowNormal
noncomputable section
variable {C S E : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "ip" => inner ℝ

/-- The literal β velocity vector is perpendicular to both retained
directions at original O_{1/p}; thus both retained coordinates stay
fixed during the upper-density IBP. -/
theorem actual (l e n : C) {χ p : ℝ}
    (hl : ip l l=1+χ) (he : ip e e=1) (hle : ip l e=1)
    (hn : ip l n=0) (hen : ip e n=0) (hnn : ip n n=1)
    (hχ : 0≤χ) (hχ₁ : χ≤128/127) (hp : 10≤p) (q : E) :
    read (S:=S) n (path l e χ p (1/p))
      (dir (betaSpeed e (e-l) (gain p)) q : Tape S C E)=0 := by
  obtain ⟨hP,hr⟩ := exact_endpoint l e n hl he hle hn hen hnn hχ hχ₁ hp
  have hE : ip (e-l) n=0 := by rw [inner_sub_left,hen,hn,sub_zero]
  obtain ⟨hR,hRN,hVN,hVR⟩ := unit_tangent e (e-l) n hen hE hP
  rw [hr] at hR hRN hVR
  exact (normal (S:=S) n (path l e χ p (1/p)) (betaSpeed e (e-l) (gain p)) q
    hR hRN hVN hVR).2

end
end ColdStartV13.VisitTerminalBetaWeakRowPort
#print axioms ColdStartV13.VisitTerminalBetaWeakRowPort.actual
