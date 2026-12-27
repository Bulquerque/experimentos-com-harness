import Model
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Coin
def M1r : Word := [true,false,true,true,true,true,false]
def M1cl : Word → Nat
  | false::true::true::true::true::false::_ => 6
  | true::true::true::true::false::_ => 5
  | true::true::true::false::_ => 4
  | true::true::false::_ => 3
  | true::false::_ => 2
  | false::_ => 1
  | _ => 0
def M1advance : Nat → Bool → Option Nat
  | 0,false => some 1
  | 0,true => some 0
  | 1,false => some 1
  | 1,true => some 2
  | 2,false => some 1
  | 2,true => some 3
  | 3,false => some 1
  | 3,true => some 4
  | 4,false => some 1
  | 4,true => some 5
  | 5,false => some 6
  | 5,true => some 0
  | 6,false => some 1
  | 6,true => none
  | _,_ => none
def M1 : Machine := ⟨M1r,7,M1cl,M1advance⟩
theorem M1_ok : verified M1 := by unfold verified; decide
#print axioms M1_ok
end Coin
