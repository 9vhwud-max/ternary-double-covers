import Ternary.CurlewSpike

/-! The two centre ranges complete the ten-pair bound. -/
namespace Ternary.Curlew
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Egret Stilt
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem Lock.impossible (F : Lock A s) : False := by
  have T := F.base
  have e := T.cut s; rw [F.root] at e
  have t := T.total
  obtain ⟨v,i,j,a,b,f⟩ := frame_one s
  rw [f.sum] at t
  have := hub A f
  rcases F.congruence with h|h
  · have p (k) (sk : s≠k) : 22≤2*dues A k+Xij A s k := by
      have z := F.off k sk.symm
      have u := T.blank z
      have y := T.ray (.inr F.root) z
      omega
    have := p v f.rs; have := p i f.ri; have := p j f.rj; have := p a f.ra; have := p b f.rb
    have := fifth_far e h; omega
  have p (k) (sk : s≠k) : 22+Xij A s k≤2*dues A k := by
    have z := F.off k sk.symm
    have u := T.blank z
    have y := T.ray (.inr F.root) z
    have := F.ray sk.symm
    have := F.large h sk.symm
    omega
  have := p v f.rs; have := p i f.ri; have := p j f.rj; have := p a f.ra; have := p b f.rb
  have := fifth e (.inl rfl); omega

theorem ten_pairs (h : Double A) (a : C A 0=0) (b : C A 1=5)
    (c : C A 2=10) : 16≤C A 3 := by
  by_cases e : 16≤C A 3
  · exact e
  have T : Ten A := ⟨h,a,b,c,by have := mod32 h; omega⟩
  rcases shapes h a b with ⟨s,t⟩|⟨r,s,f⟩
  · exact (T.lock t).impossible.elim
  exact (T.split f).elim

end Ternary.Curlew
