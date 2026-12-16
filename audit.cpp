// Independent projected-coverage audit for odd 3 <= SIDE <= 13.
// Build on x86-64 with g++ -O3 -std=c++17 -DSIDE=13 audit.cpp -o audit.
// Each index in a byte vector holds a line count. No reflection of board sums.
// A collision in the 42-bit signature can only KEEP an extra pair.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
#include <emmintrin.h>
using namespace std;
#ifndef SIDE
#define SIDE 13
#endif
constexpr int p=SIDE;
static_assert(p%2&&p<=13&&p>=3);
using Word=uint64_t;
using V=vector<int>;
vector<V> pool;
constexpr Word mask=(1ULL<<21)-1;
void listProfiles(int left,V& v){
 if(!left){
  if(!v.back()||v.size()<2)return;
  V w(v.rbegin(),v.rend());
  if(v<=w)pool.push_back(v);
 }else if(v.size()<p){
  for(int i=(v.empty()?1:0);i<=left;i++){
   v.push_back(i);listProfiles(left-i,v);v.pop_back();
  }
 }
}
__m128i atoms[2*p],cap;
int nAtoms;
int makeAtoms(V v){
 int n=0;
 for(int i=0;i<2;i++){
  for(int j=0;j+int(v.size())<=p;j++){
   alignas(16) unsigned char a[16]={};
   copy(v.begin(),v.end(),a+j);atoms[n++]=_mm_load_si128((__m128i*)a);
  }
  V w(v.rbegin(),v.rend());if(w==v)break;v=w;
 }
 return n;
}
Word signature(__m128i x){
 Word lo=_mm_cvtsi128_si64(x);
 Word hi=_mm_cvtsi128_si64(_mm_srli_si128(x,8));
 Word z=lo*0xd6e8feb86659fd93ULL+hi*0xa0761d6478bd642fULL;
 z=(z^(z>>32))*0xe7037ed1a0b428dbULL;
 return (z>>22)<<22;
}
Word *a;size_t used,capacity;
void search(__m128i v,int start,int need, Word id){
 if(!need){
  if(used==capacity)abort();
  if(id>>21)v=_mm_sub_epi8(cap,v);
  a[used++]=signature(v)|id;
  return;
 }
 for(int j=start;j<nAtoms;j++){
  auto w=_mm_add_epi8(v,atoms[j]);
  if(!_mm_movemask_epi8(_mm_cmpgt_epi8(w,cap)))search(w,j,need-1,id);
 }
}
void print(const V& v){cout<<"[";for(int m:v)cout<<m<<" ";cout<<"]";}
int main(){
 V v;listProfiles(p,v);assert(pool.size()<(1u<<21));
 cout<<"side "<<p<<" profiles "<<pool.size()<<endl;
 cap=_mm_set1_epi8(p);
 // Make unused coordinates of the target zero as well.
 for(int j=0;j<16-p;j++)cap=_mm_srli_si128(cap,1);
 capacity=p==13?645000000:25000000;
 a=new Word[capacity];
 for(int t=p/2;t>0;t--){
  used=0;
  for(Word id=0;id<pool.size();id++){
   nAtoms=makeAtoms(pool[id]);
   search(_mm_setzero_si128(),0,t,id);
   search(_mm_setzero_si128(),0,p-t,id|(1u<<21));
  }
  cout<<t<<" records "<<used<<flush;
  sort(a,a+used);
  auto end=unique(a,a+used);
  set<pair<Word,Word>> edges;
  for(auto i=a;i<end;){
   auto k=i;
   while(k!=end && (*k>>22)==(*i>>22))++k;
   auto b=lower_bound(i,k,(*i&~mask)|(1u<<21));
   for(auto x=i;x<b;++x)for(auto y=b;y<k;++y)
    edges.emplace(*x&mask,*y&mask);
   i=k;
  }
  cout<<" candidate edges "<<edges.size()<<endl;
  for(auto [x,y]:edges)if(x<=y && edges.count({y,x})){
   cout<<"reciprocal ";print(pool[x]);print(pool[y]);cout<<endl;
  }
 }
 delete[] a;
}
