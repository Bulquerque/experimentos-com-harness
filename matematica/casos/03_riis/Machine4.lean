import Model
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Coin
def M4r : Word := [true,false,false,false,false,false,false,false,true,false]
def M4cl : Word → Nat
  | false::false::false::false::false::false::false::true::false::_ => 9
  | false::false::false::false::false::false::true::false::_ => 8
  | false::false::false::false::false::true::false::_ => 7
  | false::false::false::false::true::false::_ => 6
  | false::false::false::true::false::_ => 5
  | false::false::true::false::_ => 4
  | false::true::false::_ => 3
  | true::false::_ => 2
  | false::_ => 1
  | _ => 0
def M4advance : Nat → Bool → Option Nat
  | 0,false => some 1
  | 0,true => some 0
  | 1,false => some 1
  | 1,true => some 2
  | 2,false => some 3
  | 2,true => some 0
  | 3,false => some 4
  | 3,true => some 2
  | 4,false => some 5
  | 4,true => some 2
  | 5,false => some 6
  | 5,true => some 2
  | 6,false => some 7
  | 6,true => some 2
  | 7,false => some 8
  | 7,true => some 2
  | 8,false => some 9
  | 8,true => some 2
  | 9,false => some 1
  | 9,true => none
  | _,_ => none
def M4 : Machine := ⟨M4r,10,M4cl,M4advance⟩
theorem M4_ok : verified M4 := by unfold verified; decide
#print axioms M4_ok
end Coin
