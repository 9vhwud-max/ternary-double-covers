import Ternary.SurgeTightPeak
namespace Ternary.Active.Refine.Foot.Offset.AuroraT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

theorem full120 (h : Double L) (w : Five L) (s : Island L K a i)
    (eq : 10*subtotal K (emptyAt L)+8*subtotal K (multiple L)=12*subtotal K (occupied L))
    (m : subtotal K (multiple L)=0) (e : subtotal K (spare L) ≤29)
    (u : subtotal K (emptyAt L) ≤240) : subtotal K (emptyAt L)<120 := by
  apply Nat.lt_of_not_ge;intro b
  obtain ⟨j,f,r⟩ := saturate h w s m (by omega) (by omega)
  have t : Regular L K a i j := ⟨f,fun n z g => PrismT.Tight.early ⟨h,w,s,eq⟩ m e n z g⟩
  exact SurgeT.limit t (by omega) (by omega) (by omega)

end Ternary.Active.Refine.Foot.Offset.AuroraT
