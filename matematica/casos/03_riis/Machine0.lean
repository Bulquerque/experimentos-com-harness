import Model
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Coin
def M0r : Word := [false,false,true,false,false,false,false,false,false,false,false]
def M0cl : Word → Nat
  | false::true::false::false::false::false::false::false::false::false::_ => 10
  | true::false::false::false::false::false::false::false::false::_ => 9
  | false::false::false::false::false::false::false::false::_ => 8
  | false::false::false::false::false::false::false::_ => 7
  | false::false::false::false::false::false::_ => 6
  | false::false::false::false::false::_ => 5
  | false::false::false::false::_ => 4
  | false::false::false::_ => 3
  | false::false::_ => 2
  | false::_ => 1
  | _ => 0
def M0advance : Nat → Bool → Option Nat
  | 0,false => some 1
  | 0,true => some 0
  | 1,false => some 2
  | 1,true => some 0
  | 2,false => some 3
  | 2,true => some 0
  | 3,false => some 4
  | 3,true => some 0
  | 4,false => some 5
  | 4,true => some 0
  | 5,false => some 6
  | 5,true => some 0
  | 6,false => some 7
  | 6,true => some 0
  | 7,false => some 8
  | 7,true => some 0
  | 8,false => some 8
  | 8,true => some 9
  | 9,false => some 10
  | 9,true => some 0
  | 10,false => none
  | 10,true => some 0
  | _,_ => none
def M0 : Machine := ⟨M0r,11,M0cl,M0advance⟩
theorem M0_ok : verified M0 := by unfold verified; decide
#print axioms M0_ok
end Coin
