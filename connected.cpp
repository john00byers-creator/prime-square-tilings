// Connected tiles only. Generate all fixed corner shapes by frontier expansion.
// Build with g++ -O3 -std=c++17 -DSIDE=17 connected.cpp -o connected
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
#ifndef SIDE
#define SIDE 17
#endif
constexpr int p=SIDE;
static_assert(p>=3&&p<=25&&p%2);
using U=uint32_t;
using L=uint64_t;
constexpr U full=(1u<<p)-1;
struct Shape {
 U rows[p];
 int offset;
 int width,height;
};
Shape version[8];
int cells[p],frontier[4*p];
constexpr int stride=p+2, root=stride+1;
bool marked[stride*stride];
U board[p];
L total,checked,nodes,solutions;
bool cover(int y){
 nodes++;
 while(y<p&&board[y]==full)y++;
 if(y==p)return true;
 int x=__builtin_ctz(full^board[y]);
 for(const Shape& tile:version){
  int i=x-tile.offset;
  if(i<0||i+tile.width>p||tile.height+y>p)continue;
  int j=0;
  for(;j<tile.height;j++)if((tile.rows[j]<<i)&board[y+j])break;
  if(j<tile.height)continue;
  for(j=0;j<tile.height;j++)board[y+j]|=tile.rows[j]<<i;
  if(cover(y))return true;
  for(j=0;j<tile.height;j++)board[y+j]^=tile.rows[j]<<i;
 }
 return false;
}
void test(int diff,int w,int h){
 total++;
 // For this particular corner cell the whole board may be transposed.
 // All congruent copies have identical absolute checkerboard imbalance.
 if(w<h || abs(diff)!=1)return;
 checked++;
 for(int g=0;g<8;g++){
  auto& a=version[g];a.width=(g&4)?h:w;a.height=(g&4)?w:h;
  fill_n(a.rows,a.height,0u);
  for(int c:cells){
   int x=c%stride-1,y=c/stride-1;
   if(g&1)x=w-1-x;
   if(g&2)y=h-1-y;
   if(g&4)swap(x,y);
   a.rows[y]|=1u<<x;
  }
  a.offset=__builtin_ctz(a.rows[0]);
 }
 fill_n(board,p,0u);
 copy_n(version[0].rows,h,board);
 if(cover(0)){
  solutions++;
  cout<<"corner tile "<<w<<" x "<<h;
  for(int j=0;j<h;j++)cout<<" "<<version[0].rows[j];
  cout<<endl;
 }
}
void grow(int n,int start,int end,int diff,int w,int h){
 if(n==p){test(diff,w,h);return;}
 int last=end;
 for(int d:{1,-1,stride,-stride}){
  int k=cells[n-1]+d;
  if(!marked[k]){
   marked[k]=true;
   frontier[last++]=k;
  }
 }
 for(int j=start;j<last;++j){
  int k=frontier[j],x=k%stride,y=k/stride;
  cells[n]=k;
  grow(n+1,j+1,last,diff+(((x+y)&1)?-1:1),max(w,x),max(h,y));
 }
 for(int j=end;j<last;j++)marked[frontier[j]]=false;
}
int main(){
 for(int i=0;i<stride;i++){
  marked[i]=marked[stride*(stride-1)+i]=true;
  marked[i*stride]=marked[i*stride+stride-1]=true;
 }
 cells[0]=root;marked[root]=true;
 grow(1,0,0,1,1,1);
 cout<<"side "<<p<<" rooted "<<total<<" checked "<<checked<<" cover nodes "<<nodes<<" successes "<<solutions<<endl;
}
